import LeanLinter.Checks.DuplicateDef

/-!
# `near-duplicate-def`: a definition copied, with a parameter added

`Rooted.returns A R n` and `Plain.returns A n` have the same body, except that the first takes one
more parameter, `R`, and hands it on to the functions it calls. The usual cause is a file copied to
handle a more general case. The general version often covers the special one, which could then be
defined from it.

## How it decides

A definition is reduced to its outline: its explicit parameters, result type and body, without
implicit arguments, instances, universes and proofs. Functions of the target library are known in
the outline by the last part of their name, so that `Plain.step A` and `Rooted.step A` agree: a copied
file has its own version of each. What Lean generates (matchers, the bodies of recursive
definitions) is unfolded.

Then, for each explicit parameter, the check removes that parameter, the parameters whose types
mention it, and every place where one of them is passed as an argument. If what is left is the
outline of another definition, the first is that definition with a parameter added.

## Limits

Only parameters that are passed along are recognized. If the copy does something of its own with the
new parameter, or has two unrelated new parameters, or renamed the functions it calls, it is not
reported. Two functions of the same name are taken to correspond without comparing them, except for
helpers written inside the definitions (`where go ...`). Definitions `duplicate-def` would not consider are not considered here either, nor is a
definition that mentions the one it resembles.
-/

open Lean

namespace LeanLinter

/-- Outlines larger than this are not compared. -/
private def maxOutline : Nat := 4000

/-- What building an outline needs to know. -/
private structure OutlineCtx where
  env : Environment
  inTarget : Name → Bool

/-- Building an outline counts down the nodes left, and fails when there are none. -/
private abbrev OutlineM := ReaderT OutlineCtx (StateT Nat Option)

/-- The name a constant goes by in an outline. -/
private def outlineName (c : Name) : OutlineM Name := do
  return if (← read).inTarget c then .mkSimple (lastString (userName c)) else c

mutual

/-- The outline of `e`. -/
private partial def outline (e : Expr) : OutlineM Expr := do
  let fuel ← get
  if fuel == 0 then failure
  set (fuel - 1)
  match e with
  | .mdata _ b => outline b
  | .lam _ _ b _ => return .lam .anonymous (.sort .zero) (← outline b) .default
  | .forallE _ t b _ => return .forallE .anonymous (← outline t) (← outline b) .default
  | .letE _ _ v b _ => return .letE .anonymous (.sort .zero) (← outline v) (← outline b) false
  | .proj s i b => return .proj (← outlineName s) i (← outline b)
  | .sort _ => return .sort .zero
  | .const .. | .app .. => outlineApp e.getAppFn e.getAppArgs
  | _ => return e

/-- The outline of `fn` applied to `args`. -/
private partial def outlineApp (fn : Expr) (args : Array Expr) : OutlineM Expr := do
  let env := (← read).env
  match fn with
  | .const c us =>
    let some ci := env.find? c | return mkAppN fn (← args.mapM outline)
    if ci.isThm then return .const `proof []
    if c == ``OfNat.ofNat && args.size ≥ 2 then return ← outline args[1]!
    if let .defnInfo v := ci then
      if (← read).inTarget c && (isGeneratedName c || Meta.isMatcherCore env c) then
        return ← outline ((v.value.instantiateLevelParams v.levelParams us).beta args)
    return mkAppN (.const (← outlineName c) []) (← explicitArgs ci.type args.toList)
  | .mdata _ f => outlineApp f args
  | _ => return mkAppN (← outline fn) (← args.mapM outline)

/-- The outlines of the explicit arguments among `args`, for a function of the given type. -/
private partial def explicitArgs : Expr → List Expr → OutlineM (Array Expr)
  | _, [] => return #[]
  | .mdata _ t, as => explicitArgs t as
  | .forallE _ _ b bi, a :: as => do
    let rest ← explicitArgs b as
    if bi.isExplicit then return #[← outline a] ++ rest else return rest
  | _, as => as.toArray.mapM outline

end

/-- A parameter of a definition. -/
private structure Param where
  name : Name
  fvar : FVarId
  type : Expr
  explicit : Bool

/-- The parameters of a definition with this type and value, and what is left of each. -/
private partial def openParams (type value : Expr) (ps : Array Param := #[]) :
    Array Param × Expr × Expr :=
  match type, value with
  | .mdata _ t, v => openParams t v ps
  | t, .mdata _ v => openParams t v ps
  | .forallE _ t b bi, .lam n _ v _ =>
    let id : FVarId := ⟨.num `param ps.size⟩
    openParams (b.instantiate1 (.fvar id)) (v.instantiate1 (.fvar id))
      (ps.push { name := n, fvar := id, type := t, explicit := bi.isExplicit })
  | t, v => (ps, t, v)

/-- `e` without the arguments that are one of `gone`. -/
private partial def dropArgs (gone : Array FVarId) (e : Expr) : Expr :=
  match e with
  | .app .. =>
    let args := e.getAppArgs.filter fun a => !(a.isFVar && gone.contains a.fvarId!)
    mkAppN (dropArgs gone e.getAppFn) (args.map (dropArgs gone))
  | .lam n t b bi => .lam n t (dropArgs gone b) bi
  | .forallE n t b bi => .forallE n (dropArgs gone t) (dropArgs gone b) bi
  | .letE n t v b nd => .letE n t (dropArgs gone v) (dropArgs gone b) nd
  | .proj s i b => .proj s i (dropArgs gone b)
  | e => e

/-- `e` with its free variables numbered in the order they are first met. -/
private partial def numberFVars (e : Expr) : StateM (Array FVarId) Expr := do
  match e with
  | .fvar id =>
    let seen ← get
    let i := seen.idxOf id
    if i == seen.size then set (seen.push id)
    return .fvar ⟨.num `x i⟩
  | .app f a => return .app (← numberFVars f) (← numberFVars a)
  | .lam n t b bi => return .lam n t (← numberFVars b) bi
  | .forallE n t b bi => return .forallE n (← numberFVars t) (← numberFVars b) bi
  | .letE n t v b nd => return .letE n t (← numberFVars v) (← numberFVars b) nd
  | .proj s i b => return .proj s i (← numberFVars b)
  | e => return e

/-- The outline of a whole definition, before it is made into a key. -/
private structure DefOutline where
  decl : Decl
  params : Array Param
  /-- The explicit parameters, each with the outline of its type. -/
  explicit : Array (FVarId × Expr)
  result : Expr
  body : Expr

/-- The key of an outline without the parameters `gone`. Outlines that agree have equal keys. -/
private def DefOutline.key (o : DefOutline) (gone : Array FVarId := #[]) : Expr :=
  let kept := o.explicit.filter (!gone.contains ·.1)
  let parts := kept.flatMap (fun (x, t) => #[t, .fvar x]) ++ #[o.result, o.body]
  let parts := if gone.isEmpty then parts else parts.map (dropArgs gone)
  (numberFVars (mkAppN (.sort .zero) parts)).run' #[]

private def defOutline? (ctx : OutlineCtx) (d : Decl) : Option DefOutline := do
  let .defnInfo v := d.info | none
  let (params, resultType, body) := openParams v.type v.value
  let build : OutlineM DefOutline := do
    let explicit ← (params.filter (·.explicit)).mapM fun p => return (p.fvar, ← outline p.type)
    return { decl := d, params, explicit, result := ← outline resultType, body := ← outline body }
  (·.1) <$> (build ctx).run maxOutline

/-- The number of nodes in an outline, counting a proof as nothing: two definitions that are mostly
proofs have outlines that agree without having anything in common. -/
private partial def outlineSize : Expr → Nat
  | .app f a => outlineSize f + outlineSize a
  | .lam _ _ b _ => outlineSize b
  | .forallE _ t b _ => outlineSize t + outlineSize b + 1
  | .letE _ _ v b _ => outlineSize v + outlineSize b + 1
  | .proj _ _ b => outlineSize b + 1
  | .const c _ => if c == `proof then 0 else 1
  | _ => 1

/-- `p` and the parameters that cannot be stated without it. -/
private def withDependents (params : Array Param) (p : Param) : Array FVarId :=
  params.foldl (init := #[p.fvar]) fun gone q =>
    if !gone.contains q.fvar && q.type.hasAnyFVar gone.contains then gone.push q.fvar else gone

/-- Is `b` the outline `a`, as it is or with a parameter removed? -/
private def DefOutline.extends (b a : DefOutline) : Bool :=
  let k := a.key
  b.key == k || b.params.any fun p => p.explicit && b.key (withDependents b.params p) == k

/-- Does each helper written inside `b` (`b.go`) match the one of that name inside `a`? Their names
say nothing about what they do, unlike those of functions that stand on their own. -/
private partial def helpersAgree (env : Environment) (byName : NameMap DefOutline) (b a : Decl) :
    Bool :=
  let helpers (d : Decl) : Array Name :=
    ((d.info.value?.map usedConstants).getD #[]).filter fun c =>
      -- A helper of a public definition can be private, so compare the names as written.
      (userName d.name).isPrefixOf (userName c) && c != d.name && !isGeneratedName c && !isAuxiliary env c
  let inside := helpers a
  (helpers b).all fun h =>
    match inside.find? (lastString · == lastString h) with
    | none => false
    | some h' =>
      match byName.find? h, byName.find? h' with
      | some o, some o' => o.extends o' && helpersAgree env byName o.decl o'.decl
      | _, _ => false

def nearDuplicateDefs (ctx : Ctx) : IO (Array Finding) := do
  let env := ctx.env
  let targetModules : Std.HashSet Name := ctx.decls.foldl (·.insert ·.module) {}
  let inTarget (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some i => (env.header.moduleNames[i.toNat]?).any targetModules.contains
    | none => false
  let outlines := ctx.decls.filterMap fun d =>
    if ctx.isDeprecated d.name || isInstanceLike env d || env.isProjectionFn d.name
        || !isSubstantial env d.info then none
    else (defOutline? { env, inTarget } d).filter (outlineSize ·.body ≥ minBodySize)
  let byName : NameMap DefOutline := outlines.foldl (fun m o => m.insert o.decl.name o) {}
  let mut byKey : Std.HashMap Expr (Array Decl) := {}
  for o in outlines do
    let k := o.key
    byKey := byKey.insert k ((byKey.getD k #[]).push o.decl)
  let mut out := #[]
  for o in outlines do
    -- The parameters that can be removed, each with what is left when it is. Removing either of
    -- two that are used alike leaves the same outline, so prefer one the original has no name for.
    let mut found : Array (Param × Array Decl) := #[]
    for p in o.params do
      unless p.explicit do continue
      let some originals := byKey[o.key (withDependents o.params p)]? | continue
      let originals := originals.filter fun a =>
        a.name != o.decl.name && !mentionsAny o.decl #[a.name] && !mentionsAny a #[o.decl.name]
          && helpersAgree env byName o.decl a
      unless originals.isEmpty do found := found.push (p, originals)
    let isNew := fun ((p, originals) : Param × Array Decl) =>
      originals.any fun a => (byName.find? a.name).any (!·.params.any (·.name == p.name))
    let some (p, originals) := found.find? isNew <|> found[0]? | continue
    let list := ", ".intercalate (originals.toList.map fun a =>
      s!"`{userName a.name}` ({a.module}:{a.line})")
    out := out.push <| ctx.finding "near-duplicate-def" o.decl
      s!"the same body, with one more parameter `{p.name.eraseMacroScopes}` passed along, as {list}"
  return out

def nearDuplicateDefCheck : Check where
  name := "near-duplicate-def"
  summary := "a definition that is another one with a parameter added and passed along"
  run := nearDuplicateDefs

end LeanLinter
