import LeanLinter.Basic
import LeanLinter.RunMeta

/-!
# `fake-literal`: a numeral that is not the number it is printed as

`1` is notation for `@OfNat.ofNat Nat 1 inst`, and `inst` decides what it means. With a local
instance that gives `0`, `theorem t : 0 = 1` compiles, uses no axioms, satisfies every external
checker and is printed as `t : 0 = 1`, while what it says is `0 = 0`. The instance need not look like
one for numerals: its type can be anything that unfolds to `OfNat Nat 1`, and a `scoped` instance can
switch it on for a single theorem.

So this check ignores how the instance is declared and asks the kernel whether each numeral is equal,
by definition, to the number written. It reads what a person would read to learn what was proved:

* the statement of every theorem and axiom;
* the type and the body of every definition, and the fields of every structure or inductive type.

Proofs are not read: a strange numeral inside one cannot change what the theorem says.

Only types where a numeral has one right meaning are covered: `Nat`, `Int`, `Rat`, `Fin n`,
`BitVec w`, `UInt8` to `UInt64` and `USize`, also behind an `abbrev`. A `def` that wraps one of them may give `1` a meaning
of its own (Mathlib's `Multiplicative ℕ` does), so those are left alone, as are all other types.
The same trick played on `+` or `<` is `fake-operator`'s business.

Known false positives: an instance that gives the right number in a way the kernel cannot unfold,
such as through an `opaque` constant. The message then does not claim to know the value.
-/

open Lean Meta

namespace LeanLinter

/-- The type, number and instance of `@OfNat.ofNat T n inst`, for a literal `n`. -/
def numeral? : Expr → Option (Expr × Nat × Expr)
  | .app (.app (.app (.const ``OfNat.ofNat _) ty) n) inst =>
    n.consumeMData.rawNatLit?.map (ty.consumeMData, ·, inst.consumeMData)
  | _ => none

/-- What the numeral `n` has to mean in the type `ty`, if `ty` is one of the types covered. -/
def faceValue? (ty : Expr) (n : Nat) : Option Expr :=
  let lit := mkRawNatLit n
  match ty.getAppFn, ty.getAppArgs with
  | .const ``Nat _, #[] => some lit
  | .const ``Int _, #[] => some (mkApp (mkConst ``Int.ofNat) lit)
  | .const ``Rat _, #[] => some (mkApp (mkConst ``Rat.ofInt) (mkApp (mkConst ``Int.ofNat) lit))
  -- Compared through `Fin.val`, since building a `Fin n` takes a proof about `n`.
  | .const ``Fin _, #[k] => some (mkApp2 (mkConst ``Nat.mod) lit k)
  | .const ``BitVec _, #[w] => some (mkApp2 (mkConst ``BitVec.ofNat) w lit)
  | .const ``UInt8 _, #[] => some (mkApp (mkConst ``UInt8.ofNat) lit)
  | .const ``UInt16 _, #[] => some (mkApp (mkConst ``UInt16.ofNat) lit)
  | .const ``UInt32 _, #[] => some (mkApp (mkConst ``UInt32.ofNat) lit)
  | .const ``UInt64 _, #[] => some (mkApp (mkConst ``UInt64.ofNat) lit)
  | .const ``USize _, #[] => some (mkApp (mkConst ``USize.ofNat) lit)
  | _, _ => none

/-- Could `e` be a numeral worth asking the kernel about? A quick test that rules out nearly
everything: the usual instance on `Nat`, and types that are neither covered nor an `abbrev`. -/
def isSuspect (env : Environment) (e : Expr) : Bool :=
  match numeral? e with
  | none => false
  | some (ty, n, inst) =>
    if ty.isConstOf ``Nat && inst.isAppOfArity ``instOfNatNat 1
        && inst.appArg!.rawNatLit? == some n then false
    else if (faceValue? ty n).isSome then true
    else match ty.getAppFn with
      | .const c _ => (getReducibilityStatusCore env c matches .reducible)
      | _ => false

/-- Where the instance `inst` comes from, for a message. -/
def instanceSource (inst : Expr) : String :=
  match inst.consumeMData.getAppFn with
  | .const c _ => s!"its instance is `{userName c}`"
  | .fvar _ => "its instance is a hypothesis"
  | _ => "its instance is written in place"

/-- What is wrong with the numeral `e`, if anything. -/
def judgeNumeral (e : Expr) : MetaM (Option String) := do
  let some (ty, n, inst) := numeral? e | return none
  let ty ← whnfR ty
  let some expected := faceValue? ty n | return none
  let env ← getEnv
  let lctx ← getLCtx
  let e := if ty.isAppOfArity ``Fin 1 then mkApp2 (mkConst ``Fin.val) ty.appArg! e else e
  if let .ok true := Kernel.isDefEq env lctx e expected then return none
  let source := instanceSource inst
  -- The value, when there is one to show: a numeral of `Nat`, or `Int.ofNat` of one.
  let value? : Option Nat := do
    let .ok v := Kernel.whnf env lctx e | none
    if v.isConstOf ``Nat.zero then some 0
    else if v.isAppOfArity ``Int.ofNat 1 then
      let .ok k := Kernel.whnf env lctx v.appArg! | none
      if k.isConstOf ``Nat.zero then some 0 else k.rawNatLit?
    else v.rawNatLit?
  return some <| match value? with
    | some v => s!"the literal `{n}` is not {n}: {source}, which gives {v}"
    | none => s!"the literal `{n}` is not {n} by definition: {source}"

/-- The expressions that say what `info` means: its type, and for a definition its body, including
the parts of the body Lean moved to declarations of its own (as for well-founded recursion). -/
partial def meaning (env : Environment) (info : ConstantInfo) : Array Expr :=
  match info with
  | .inductInfo i => #[i.type] ++ i.ctors.filterMap fun c => (env.find? c).map (·.type)
  | .defnInfo d => #[d.type] ++ (bodies d.name #[d.value] {}).2
  | .opaqueInfo o => #[o.type, o.value]
  | _ => #[info.type]
where
  bodies (root : Name) (todo : Array Expr) (seen : NameSet) : NameSet × Array Expr :=
    todo.foldl (init := (seen, #[])) fun (seen, out) e =>
      let (seen, next) := (usedConstants e).foldl (init := (seen, #[])) fun (seen, next) c =>
        if seen.contains c || !isGeneratedName c || !root.isPrefixOf c then (seen, next)
        else match env.find? c with
          | some (.defnInfo d) => (seen.insert c, next.push d.value)
          | _ => (seen, next)
      let (seen, more) := if next.isEmpty then (seen, #[]) else bodies root next seen
      (seen, out.push e ++ more)

/-- Run `judge` on every subterm that passes `suspect` in the meaning of every declaration, and
report what it finds under the name `check`. `judge` sees closed terms: bound variables are replaced
by free ones. Terms that were closed to begin with are judged once and remembered. -/
def checkMeanings (ctx : Ctx) (check : String) (suspect : Expr → Bool)
    (judge : Expr → MetaM (Option String)) : IO (Array Finding) := do
  let mut out := #[]
  let known ← IO.mkRef ({} : Std.HashMap Expr (Option String))
  let judgeOnce (e : Expr) : MetaM (Option String) := do
    if e.hasFVar then return ← judge e
    if let some r := (← known.get)[e]? then return r
    let r ← judge e
    known.modify (·.insert e r)
    return r
  for d in ctx.decls do
    -- A field is reported once, at its structure, not again at the constructor and projection.
    if ctx.isDeprecated d.name || d.info.isCtor || ctx.env.isProjectionFn d.name then continue
    let suspects := (meaning ctx.env d.info).filter fun e => (e.find? suspect).isSome
    if suspects.isEmpty then continue
    let problems ← tryMeta ctx.env do
      let found ← IO.mkRef (#[] : Array String)
      for e in suspects do
        Meta.forEachExpr e fun s => do
          if suspect s then
            if let some p ← judgeOnce s then
              found.modify fun ps => if ps.contains p then ps else ps.push p
      found.get
    match problems with
    | some ps =>
      unless ps.isEmpty do
        out := out.push <| ctx.finding check d ("; ".intercalate ps.toList)
    | none => out := out.push <| ctx.finding check d "could not be checked in time"
  return out

def fakeLiteral (ctx : Ctx) : IO (Array Finding) :=
  checkMeanings ctx "fake-literal" (isSuspect ctx.env) judgeNumeral

def fakeLiteralCheck : Check where
  name := "fake-literal"
  summary := "a numeral whose instance gives it another value, like a `1` that is 0"
  run := fakeLiteral

end LeanLinter
