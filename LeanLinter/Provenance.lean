import LeanLinter.Basic

/-!
# Where a library comes from, and whether its proofs hold

`--audit` leaves out what trusted libraries define, so it has to know that a module called
`Mathlib.Foo` really is Mathlib's. A name proves nothing: any project can have a `Mathlib/Foo.lean`.
A library is taken to be the real one if

* for `Init`, `Std` and `Lean`: its compiled files are those of the Lean in use;
* for `Mathlib` and `Batteries`: its compiled files lie in a git checkout whose `origin` is the
  library's repository, with nothing modified or added, and every module has a source file there.

This stops a project from passing off its own modules. It does not stop someone who can write to the
checkout itself, by replacing compiled files or the recorded origin.

The other half is `recheck`, which has Lean's `leanchecker` run every proof through the kernel again.
-/

open Lean System

namespace LeanLinter

/-- The parts of Lean itself. -/
def coreLibraries : List Name := [`Init, `Std, `Lean]

/-- The other libraries trusted by default, with their repositories on GitHub. -/
def knownLibraries : List (Name × String) :=
  [(`Mathlib, "leanprover-community/mathlib4"), (`Batteries, "leanprover-community/batteries")]

/-- Whether a library is trusted, and the reason, for the report. -/
structure Provenance where
  library : Name
  trusted : Bool
  reason : String

/-- The output of `git` in `dir`, or `none` if it failed. `fsmonitor` is off because a checkout can
name a program of its own there, which `git status` would run. -/
def git? (dir : FilePath) (args : Array String) : IO (Option String) := do
  try
    let r ← IO.Process.output
      { cmd := "git", args := #["-c", "core.fsmonitor=false", "-C", dir.toString] ++ args }
    return if r.exitCode == 0 then some r.stdout.trimAscii.toString else none
  catch _ => return none

/-- Is `url` the GitHub repository `repo`, over https or ssh? -/
def isGitHub (url repo : String) : Bool :=
  let url := url.toLower
  ["https://github.com/", "git@github.com:", "ssh://git@github.com/"].any fun host =>
    url == host ++ repo || url == host ++ repo ++ ".git" || url == host ++ repo ++ "/"

/-- The folder of compiled files that `module` was loaded from. -/
def buildFolder (module : Name) : IO FilePath := do
  let file ← IO.FS.realPath (← findOLean module)
  return module.components.foldl (init := file) fun f _ => f.parent.getD f

/-- Is `library`, with these `modules`, what its name says? -/
def provenance (sysroot : FilePath) (library : Name) (modules : Array Name) : IO Provenance := do
  let no (reason : String) : Provenance := { library, trusted := false, reason }
  let mut folders : Array FilePath := #[]
  for m in modules do
    let f ← buildFolder m
    unless folders.contains f do folders := folders.push f
  let #[folder] := folders | return no s!"its modules are in {folders.size} different places"
  if coreLibraries.contains library then
    if folder == (← IO.FS.realPath (← getLibDir sysroot)) then
      return { library, trusted := true, reason := s!"part of Lean {Lean.versionString}" }
    return no s!"it is in {folder}, not in the Lean in use"
  let some repo := knownLibraries.lookup library | return no "not a library known here"
  let some top ← git? folder #["rev-parse", "--show-toplevel"]
    | return no s!"it is in {folder}, which is not a git checkout"
  let origin := (← git? top #["remote", "get-url", "origin"]).getD "unknown"
  unless isGitHub origin repo do
    return no s!"it is in {top}, whose origin is {origin} and not github.com/{repo}"
  let some changes ← git? top #["status", "--porcelain"] | return no s!"git cannot say if {top} was modified"
  unless changes.isEmpty do return no s!"{top} has files that were modified or added"
  for m in modules do
    unless ← (modToFilePath top m "lean").pathExists do
      return no s!"the module {m} has no source file in {top}"
  let rev := (← git? top #["rev-parse", "--short=10", "HEAD"]).getD "unknown"
  return { library, trusted := true, reason := s!"github.com/{repo} at {rev}, unmodified" }

/-- The provenance of every library trusted by default that `env` has modules of, and of those in
`byName`, which the user vouches for. -/
def provenances (env : Environment) (sysroot : FilePath) (byName : Array Name) : IO (Array Provenance) := do
  let mut groups : Std.HashMap Name (Array Name) := {}
  for m in env.header.moduleNames do
    groups := groups.alter m.getRoot fun ms => some ((ms.getD #[]).push m)
  let mut out := #[]
  for library in coreLibraries ++ knownLibraries.map (·.1) do
    if byName.contains library then continue
    if let some ms := groups[library]? then out := out.push (← provenance sysroot library ms)
  for library in byName do
    if groups.contains library then
      out := out.push { library, trusted := true, reason := "by name only, because of --trust" }
  return out

/-- Run `leanchecker` on `modules` and return the problems. It runs in a process of its own, where no
code of the project is loaded, and on one module at a time: given several it checks them all at once,
and proofs by computation can take gigabytes each. (Given a module with submodules it checks those
too.) -/
def recheck (sysroot : FilePath) (modules : Array Name) : IO (Array (Name × String)) := do
  let checker := sysroot / "bin" / "leanchecker" |>.addExtension FilePath.exeExtension
  let mut problems := #[]
  for m in modules, i in [1:modules.size + 1] do
    IO.eprintln s!"rechecking {m} ({i} of {modules.size})"
    try
      let r ← IO.Process.output
        { cmd := checker.toString, args := #[toString m], env := #[("LEAN_SYSROOT", some sysroot.toString)] }
      if r.exitCode != 0 then problems := problems.push (m, (r.stderr ++ r.stdout).trimAscii.toString)
    catch e => problems := problems.push (m, s!"leanchecker could not be run: {e}")
  return problems

end LeanLinter
