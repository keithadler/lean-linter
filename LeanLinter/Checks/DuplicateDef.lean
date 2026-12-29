import LeanLinter.Checks.Duplicates

/-!
# `duplicate-def`: definitions copied, and lemmas about the copies

* Two definitions with the same type and the same body, up to the names of bound variables and
  universes, neither of which mentions the other.
* Two theorems whose statements are the same once each copied definition is read as its original.
  `duplicate` cannot see these: `A.weight t p ≤ A.weight u p` and `B.weight t p ≤ B.weight u p`
  mention different constants, even when `A.weight` and `B.weight` are copies.

## How it decides

Every constant of the target library gets a representative: the first constant found with the same
type and body, after the constants in those have been replaced by their own representatives. So a
copied definition that calls another copied definition is still recognized. What Lean generates
along the way (matchers, auxiliary proofs) is given a representative too but never reported, and
theorems are compared by statement only, since any two proofs of one statement are equal.

Not considered copies: definitions of types (`Additive α` and `OrderDual α` are both `α`, on
purpose), and bodies too small to mean much. Instances are `duplicate-instance`'s business, and
theorems whose statements are already the same as written are `duplicate`'s.

## Limits

Copied structures and inductive types are different types to Lean, so definitions and theorems
about them do not match. Neither do bodies that are equal only after unfolding or rewriting, nor
definitions with an extra parameter. Some copies are on purpose: two notions that happen to have
the same formula.
-/

open Lean

namespace LeanLinter

/-- The least `visibleSize` of a body for two definitions sharing it to count as copies: `n + 1`
has 3, `n % 2 = 0` has 5. -/
def minBodySize : Nat := 5

/-- Roughly how much of `e` a person wrote: its nodes without implicit and instance arguments,
with a numeral counting as one. With `expand`, a constant Lean generated counts for its body: the
body of a recursive definition is moved into one. Counting starts from `n` and stops at `cap`,
because a term that shares subterms can have exponentially many nodes. -/
partial def visibleSize (env : Environment) (e : Expr) (expand := true) (cap := minBodySize)
    (n := 0) : Nat :=
  if n ≥ cap then n else
  match e with
  | .mdata _ b => visibleSize env b expand cap n
  | .proj _ _ b => visibleSize env b expand cap (n + 1)
  | .lam _ _ b _ => visibleSize env b expand cap n
  | .forallE _ t b _ => visibleSize env b expand cap (visibleSize env t expand cap (n + 1))
  | .letE _ _ v b _ => visibleSize env b expand cap (visibleSize env v expand cap (n + 1))
  | .app .. =>
    let fn := e.getAppFn
    if fn.isConstOf ``OfNat.ofNat then n + 1 else
    let type? := fn.constName?.bind env.find? |>.map (·.type)
    go type? e.getAppArgs.toList (visibleSize env fn expand cap n)
  | .const c _ =>
    match expand && isGeneratedName c, env.find? c with
    | true, some (.defnInfo v) => visibleSize env v.value false cap n
    | _, _ => n + 1
  | _ => n + 1
where
  go : Option Expr → List Expr → Nat → Nat
    | some (.forallE _ _ b bi), a :: as, n =>
      go (some b) as (if bi.isExplicit then visibleSize env a expand cap n else n)
    | some (.mdata _ t), as, n => go (some t) as n
    | _, as, n => as.foldl (fun n a => visibleSize env a expand cap n) n

/-- Does this definition produce a type, as `def Additive (α : Type u) := α` does? A predicate,
which produces a `Prop`, does not count. -/
def definesType (ci : ConstantInfo) : Bool :=
  match conclusion ci.type with
  | .sort u => !u.isZero
  | _ => false

/-- Can a hand-written definition with the same type and value as `ci` be called a copy of it? -/
def isSubstantial (env : Environment) (ci : ConstantInfo) : Bool :=
  match ci with
  | .defnInfo v => !definesType ci && visibleSize env v.value ≥ minBodySize
  | _ => false

/-- `e` without metadata, and with each constant replaced by its representative. -/
private partial def replaceConsts (rep : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (replaceConsts rep b)
    | .const c us => (rep.find? c).map (.const · us)
    | _ => none

/-- What is known so far while choosing representatives. -/
private structure CanonState where
  /-- Constants already looked at, or being looked at. -/
  visited : NameSet := {}
  /-- The representative of each constant that has one other than itself. -/
  rep : NameMap Name := {}
  /-- The first constant found with a given type and value; theorems have no value here. -/
  first : Std.HashMap (Expr × Option Expr) Name := {}
  /-- The key of each constant compared. -/
  keys : NameMap (Expr × Option Expr) := {}

/-- Choose a representative for `n`, after doing so for every constant it depends on. -/
private partial def canonicalize (env : Environment) (inTarget : Name → Bool) (n : Name) :
    StateM CanonState Unit := do
  if (← get).visited.contains n || !inTarget n then return
  modify fun s => { s with visited := s.visited.insert n }
  let some ci := env.find? n | return
  let value? ← match ci with
    | .thmInfo _ => pure none
    | .defnInfo v => pure (some v.value)
    | _ => return
  for c in usedConstants ci.type do canonicalize env inTarget c
  if let some v := value? then
    for c in usedConstants v do canonicalize env inTarget c
  -- A small definition, or one of a type, stands for itself, so that nothing about it is confused
  -- with a lemma about another. What Lean generated has no meaning of its own to confuse.
  unless ci.isThm || isGeneratedName n || isAuxiliary env n || isSubstantial env ci do return
  let params := ci.levelParams.zipIdx.map fun (_, i) => Level.param (Name.mkSimple s!"u{i}")
  let rep := (← get).rep
  let normalize (e : Expr) := replaceConsts rep (e.instantiateLevelParams ci.levelParams params)
  let key := (normalize ci.type, value?.map normalize)
  modify fun s =>
    let s := { s with keys := s.keys.insert n key }
    match s.first[key]? with
    | some r => { s with rep := s.rep.insert n r }
    | none => { s with first := s.first.insert key n }

/-- Is `d` an instance? One that is `local` or `scoped` elsewhere is recognized by its class. -/
def isInstanceLike (env : Environment) (d : Decl) : Bool :=
  Meta.isInstanceCore env d.name || (conclusion d.info.type).getAppFn.constName?.any (isClass env)

/-- `` `a` (Module:12), `b` (Other:34) `` -/
private def describe (g : Array Decl) : String :=
  ", ".intercalate (g.map fun d => s!"`{userName d.name}` ({d.module}:{d.line})").toList

def duplicateDefs (ctx : Ctx) : IO (Array Finding) := do
  let env := ctx.env
  let targetModules : Std.HashSet Name := ctx.decls.foldl (·.insert ·.module) {}
  let inTarget (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some i => (env.header.moduleNames[i.toNat]?).any targetModules.contains
    | none => false
  let (_, state) := (ctx.decls.forM fun d => canonicalize env inTarget d.name).run {}
  let mut groups : Std.HashMap (Expr × Option Expr) (Array Decl) := {}
  for d in ctx.decls do
    if ctx.isDeprecated d.name || isInstanceLike env d || env.isProjectionFn d.name then
      continue
    let some key := state.keys.find? d.name | continue
    groups := groups.insert key ((groups.getD key #[]).push d)
  let mut out := #[]
  for (_, g) in groups do
    if g.size < 2 then continue
    let independent := g.filter (!mentionsAny · (g.map (·.name)))
    -- Several declarations generated from one line of source are not copies.
    let sources := (independent.map fun d => (d.module, d.line)).toList.eraseDups
    if sources.length < 2 then continue
    let ordered := independent.qsort fun a b =>
      a.module.toString < b.module.toString || (a.module == b.module && a.line < b.line)
    if ordered[0]!.info.isThm then
      -- Statements that are the same as written are reported by `duplicate`.
      let written := (ordered.map (normalizedType ·.info)).toList.eraseDups
      if written.length < 2 then continue
      out := out.push <| ctx.finding "duplicate-def" ordered[0]!
        s!"the same statement about copied definitions: {describe ordered}"
    else
      out := out.push <| ctx.finding "duplicate-def" ordered[0]!
        s!"defined separately with the same type and body: {describe ordered}"
  return out

def duplicateDefCheck : Check where
  name := "duplicate-def"
  summary := "two definitions with the same type and body, or two theorems that differ only in which copy they are about"
  run := duplicateDefs

end LeanLinter
