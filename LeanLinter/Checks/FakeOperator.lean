import LeanLinter.Checks.FakeLiteral

/-!
# `fake-operator`: a `+` that does not add

`fake-literal` for operators. `x + 2` is notation for `@HAdd.hAdd Nat Nat Nat inst x 2`, and with a
local instance that returns its first argument, `theorem t (x : Nat) : x + 2 = x` compiles, uses no
axioms and is printed just like that.

For every operator applied to one of the built-in number types (those of `fake-literal`), this asks
the kernel whether the operator is equal, by definition, to the usual one. The usual one is whatever
instance search finds in an environment holding only Lean's `Init`, so nothing the linted library
declares can change the standard it is held to. Going through a different instance is fine: Mathlib's
`+` on `ℕ` often comes from a semiring, and unfolds to the same function.

It reads statements and definitions, not proofs, as `fake-literal` does.

Not covered: other types, operators `Init` does not define on the type, and operators between two
widths, such as a shift of a `BitVec 8` by a `BitVec 3`.

Known false positives: an instance equal to the usual one only by a theorem (a faster `min`, say).
The operator is right then, but seeing so takes that theorem. An operator whose instance is a variable
is reported too, since it can be anything.
-/

open Lean Meta

namespace LeanLinter

/-- The operators checked: the function, its class, how many types the class takes, and the notation. -/
def operators : List (Name × Name × Nat × String) :=
  [(``HAdd.hAdd, ``HAdd, 3, "+"), (``HSub.hSub, ``HSub, 3, "-"), (``HMul.hMul, ``HMul, 3, "*"),
   (``HDiv.hDiv, ``HDiv, 3, "/"), (``HMod.hMod, ``HMod, 3, "%"), (``HPow.hPow, ``HPow, 3, "^"),
   (``HAnd.hAnd, ``HAnd, 3, "&&&"), (``HOr.hOr, ``HOr, 3, "|||"), (``HXor.hXor, ``HXor, 3, "^^^"),
   (``HShiftLeft.hShiftLeft, ``HShiftLeft, 3, "<<<"),
   (``HShiftRight.hShiftRight, ``HShiftRight, 3, ">>>"),
   (``Add.add, ``Add, 1, "Add.add"), (``Sub.sub, ``Sub, 1, "Sub.sub"),
   (``Mul.mul, ``Mul, 1, "Mul.mul"), (``Div.div, ``Div, 1, "Div.div"),
   (``Mod.mod, ``Mod, 1, "Mod.mod"), (``Neg.neg, ``Neg, 1, "-"), (``Inv.inv, ``Inv, 1, "⁻¹"),
   (``LT.lt, ``LT, 1, "<"), (``LE.le, ``LE, 1, "≤"), (``GT.gt, ``LT, 1, ">"), (``GE.ge, ``LE, 1, "≥"),
   (``Min.min, ``Min, 1, "min"), (``Max.max, ``Max, 1, "max"), (``Dvd.dvd, ``Dvd, 1, "∣"),
   (``BEq.beq, ``BEq, 1, "=="), (``bne, ``BEq, 1, "!="),
   (``Nat.cast, ``NatCast, 1, "Nat.cast"), (``Int.cast, ``IntCast, 1, "Int.cast")]

/-- An operator with its types and instance, not yet applied to numbers. -/
structure Operator where
  fn : Expr
  cls : Name
  types : Array Expr
  inst : Expr
  symbol : String

/-- `e` as an operator with exactly its types and instance. -/
def operator? (table : Std.HashMap Name (Name × Nat × String)) (e : Expr) : Option Operator :=
  -- Almost every subterm fails here, before anything is allocated.
  if !e.isApp then none else
  match e.getAppFn with
  | fn@(.const c _) =>
    match table[c]? with
    | some (cls, k, symbol) =>
      if e.getAppNumArgs != k + 1 then none else
        let args := e.getAppArgs
        some { fn, cls, symbol, types := args.pop.map (·.consumeMData), inst := args.back! }
    | none => none
  | _ => none

/-- The instance to blame: `instHAdd` and its kind only pass on the instance they are given. -/
partial def innerInstance (inst : Expr) : Expr :=
  match inst.getAppFn with
  | .const (.str .anonymous s) _ =>
    if s.startsWith "instH" && inst.getAppNumArgs ≥ 2 then innerInstance inst.appArg! else inst
  | _ => inst

/-- Is `ty` one of the types covered? -/
def isCovered (ty : Expr) : Bool := (faceValue? ty 0).isSome

/-- The usual instance of `cls` on `types`, found among the instances of `core`. The size in `Fin n`
or `BitVec w`, which all of `types` must share, is a variable during the search, so one search per
class and family of types is enough; `cache` keeps them. -/
def usualInstance (core : Environment) (cache : IO.Ref (Std.HashMap (Name × Array Name) (Option Expr)))
    (cls : Name) (types : Array Expr) : IO (Option Expr) := do
  let sizes := types.filterMap fun t => if t.isApp then some t.appArg! else none
  if sizes.any (· != sizes[0]!) then return none
  let heads := types.map (·.getAppFn.constName!)
  let key := (cls, heads)
  let found ← match (← cache.get)[key]? with
    | some r => pure r
    | none => do
      let r ← tryMeta core do
        withLocalDeclD `n (mkConst ``Nat) fun n => do
          let ts := types.map fun t => if t.isApp then mkApp t.getAppFn n else t
          mkLambdaFVars #[n] (← instantiateMVars (← synthInstance (← mkAppM cls ts)))
      cache.modify (·.insert key r)
      pure r
  return found.map fun f => f.beta #[sizes[0]?.getD (mkRawNatLit 0)]

private unsafe def importInitImpl : IO Environment := do
  -- Has to be asked for before each import; without it the instance table stays empty.
  enableInitializersExecution
  importModules #[{ module := `Init }] {} (trustLevel := 1024) (loadExts := true)

/-- An environment with Lean's `Init` and nothing else, instances included. -/
@[implemented_by importInitImpl]
private opaque importInit : IO Environment

def fakeOperator (ctx : Ctx) : IO (Array Finding) := do
  let core ← importInit
  let cache ← IO.mkRef {}
  -- With no standard to compare with, this check would pass everything. Fail loudly instead.
  let nat := mkConst ``Nat
  if (← usualInstance core cache ``HAdd #[nat, nat, nat]).isNone then
    throw <| IO.userError "fake-operator: cannot find the usual `+` on `Nat` in `Init`"
  let table : Std.HashMap Name (Name × Nat × String) := .ofList operators
  let suspect (e : Expr) : Bool :=
    match operator? table e with
    | none => false
    | some op => op.types.all fun ty => isCovered ty || match ty.getAppFn with
      | .const c _ => (getReducibilityStatusCore ctx.env c matches .reducible)
      | _ => false
  checkMeanings ctx "fake-operator" suspect fun e => do
    let some op := operator? table e | return none
    let types ← op.types.mapM (whnfR ·)
    unless types.all isCovered do return none
    let some usual ← usualInstance core cache op.cls types | return none
    if op.inst == usual then return none
    let expected := mkApp (mkAppN op.fn types) usual
    if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) e expected then return none
    let ty := types.back!.getAppFn.constName!
    return some s!"`{op.symbol}` on `{ty}` is not the usual one: {instanceSource (innerInstance op.inst)}"

def fakeOperatorCheck : Check where
  name := "fake-operator"
  summary := "an operator on a number type that is not the usual one, like a `+` that does not add"
  run := fakeOperator

end LeanLinter
