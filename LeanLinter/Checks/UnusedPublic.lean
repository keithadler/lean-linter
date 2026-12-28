import LeanLinter.Checks.DeadPrivate
import Lean.Compiler.ExportAttr
import Lean.ProjFns

/-!
# `unused-public`: public definitions nothing uses and no theorem mentions (opt-in)

A public definition that no other declaration mentions has never been tested by the rest of the
project: if its formula is wrong, nothing breaks, and the next person to call it gets the wrong
answer. This matters most in a formalization, where a definition is meant to transcribe something
and a theorem about it is the only evidence that it does.

The check cannot tell that a definition is wrong. It points at the ones where nobody would notice.

It is opt-in, run only when `--checks` names it: in a library most public definitions are there
for other people to use, so on Mathlib or Lean core most findings would be noise.

## How it decides

Every constant in the loaded modules is scanned, generated ones included, for the candidates its
type and value mention. A definition is reported when nothing mentions it except itself and what
Lean generated from it. A hand-written `foo.bar` about `foo` does count as a use of `foo`.

Only direct uses are looked at. If `f` is used only by `g`, and nothing uses `g`, then `g` is
reported and `f` is not, until `g` is gone.

Not candidates: theorems, private definitions (`dead-private` covers them), instances, structure
projections, `main`, `@[export]`ed definitions, deprecated definitions, and code whose type
mentions `Lean` or `IO`. A definition named by an `implemented_by` is used.

## Keeping one on purpose

Give the reason in the docstring, on a line starting with `Unused:`. The reason may not be empty.

    /-- The growth term, multiplied through by `K`.

    Unused: kept for the equilibrium proofs planned next. -/

## False positives

Uses the environment does not record: `example`, `#eval`, a `notation` that nothing uses yet, a
tactic that finds the definition by attribute, and any module that was not loaded. Two definitions
that mention only each other are missed.
-/

open Lean

namespace LeanLinter

/-- Does this docstring have a line `Unused: reason`, with a reason? -/
def hasUnusedReason (doc : String) : Bool :=
  (doc.splitOn "\n").any fun l =>
    match l.splitOn "Unused:" with
    | before :: after :: rest =>
      before.toList.all Char.isWhitespace && (after :: rest).any (·.toList.any (!·.isWhitespace))
    | _ => false

/-- Is `n` a declaration Lean generated, rather than one a person wrote? -/
def isGenerated (env : Environment) (n : Name) : Bool :=
  isGeneratedName n || isAuxiliary env n || (declLine? env n).isNone

def unusedPublic (ctx : Ctx) : IO (Array Finding) := do
  let env := ctx.env
  let candidates := ctx.decls.filter fun d =>
    d.info.isDefinition && !isPrivateName d.name && d.name != `main
      && !Meta.isInstanceCore env d.name && !env.isProjectionFn d.name && !isExport env d.name
      && !isMetaLevel d.info && !ctx.isDeprecated d.name
  let candidateSet : NameSet := candidates.foldl (·.insert ·.name) {}
  let targetModules : Std.HashSet Name := ctx.decls.foldl (·.insert ·.module) {}
  let mut used : NameSet := {}
  -- Modules are listed after everything they import, so nothing before the first target module can
  -- mention a candidate. Skipping those avoids scanning all of core or Mathlib.
  let mut reached := false
  for mod in env.header.moduleNames, data in env.header.moduleData do
    reached := reached || targetModules.contains mod
    unless reached do continue
    for n in data.constNames do
      let some ci := env.find? n | continue
      -- What Lean generated from a candidate is not a use of it; what a person wrote is.
      let user := if isGenerated env n then (owner? candidateSet n).getD n else n
      let mentioned := usedConstants ci.type
        ++ ((ci.value? (allowOpaque := true)).map usedConstants).getD #[]
        ++ (Compiler.getImplementedBy? env n).toArray
      for c in mentioned do
        if c != user && candidateSet.contains c then used := used.insert c
  let mut out := #[]
  for d in candidates do
    if used.contains d.name then continue
    if let some doc ← findDocString? env d.name (includeBuiltin := false) then
      if hasUnusedReason doc then continue
    out := out.push <| ctx.finding "unused-public" d
      "public, but nothing uses it and no theorem mentions it"
  return out

def unusedPublicCheck : Check where
  name := "unused-public"
  summary := "a public definition that nothing uses and no theorem mentions"
  optIn := true
  run := unusedPublic

end LeanLinter
