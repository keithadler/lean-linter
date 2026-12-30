import LeanLinter
import LeanLinter.Provenance

/-!
# `--audit`: what a theorem asks you to read

A checked proof guarantees that the statement holds. It does not guarantee that the statement says
what it appears to say: that depends on every definition, instance and notation it is written with.
The audit of a theorem collects those in one report:

* the statement, as displayed and again without notation. The second is printed in an environment
  where no imported printer or notation is active, so nothing in the project can change its looks;
* every declaration the statement rests on, directly or through other definitions, outside the
  libraries taken as trusted, with its source;
* whether Lean's `leanchecker` accepts every proof it rests on outside those libraries;
* the axioms the proof uses;
* what the checks that bear on meaning report about any of these.

The dependencies are read from the compiled statement, not from how it is displayed, so a constant
hidden behind notation or a printer is listed all the same. Lemmas are left out: which proof a
definition contains cannot change what it means.

What it cannot do: judge whether a definition is the right one, which is what the list is for. Which
libraries are trusted, and why, is `Provenance.lean`'s business. Importing a project runs the
initializers it declares, so audit only what you would also build.
-/

open Lean Meta

namespace LeanLinter

/-- The axioms Lean's own library is built on. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The checks about what a declaration means or rests on, rather than how a library is kept. -/
def auditChecks : List String :=
  ["mislabel", "namespace", "name-shape", "doc-mislabel", "vacuous", "trust", "diamond",
   "fake-literal", "fake-operator"]

/-- The module `n` is declared in. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- The declaration called `n` as its author writes it, private or not. -/
def findDecl (env : Environment) (n : Name) : Array Name :=
  if env.contains n then #[n]
  else env.constants.fold (init := #[]) fun out c _ =>
    if isPrivateName c && privateToUserName c == n then out.push c else out

/-- The constants that `info` gets its meaning from: those in its type, and in its body unless it is
a theorem. Constructors, projections and recursors lead to their type. -/
def meaningConstants (env : Environment) (info : ConstantInfo) : Array Name :=
  match info with
  | .thmInfo t => usedConstants t.type
  | .inductInfo i => i.ctors.foldl (init := usedConstants i.type ++ i.all.toArray) fun out c =>
    out ++ ((env.find? c).map (usedConstants ·.type)).getD #[]
  | .ctorInfo c => #[c.induct]
  | .recInfo r => r.all.toArray
  | .defnInfo d => usedConstants d.type ++ usedConstants d.value
  | .opaqueInfo o => usedConstants o.type ++ usedConstants o.value
  | .axiomInfo a => usedConstants a.type
  | .quotInfo _ => #[]

/-- Everything outside the `trusted` libraries that the statement of `root` rests on, nearest first,
each with the listed declarations it uses itself. -/
def restsOn (env : Environment) (trusted : Array Name) (root : ConstantInfo) : Array (Name × Array Name) := Id.run do
  let ours (n : Name) := !trusted.contains (moduleOf env n).getRoot
  let isThm (n : Name) := (env.find? n).any (·.isThm)
  let next (info : ConstantInfo) := (meaningConstants env info).filter fun n => ours n && !isThm n
  let mut seen : NameSet := {}
  let mut queue := #[]
  for n in next root do
    if n != root.name && !seen.contains n then
      seen := seen.insert n
      queue := queue.push n
  let mut i := 0
  while h : i < queue.size do
    if let some info := env.find? queue[i] then
      for n in next info do
        if n != root.name && !seen.contains n then
          seen := seen.insert n
          queue := queue.push n
    i := i + 1
  -- What Lean made for a declaration is not listed beside it: a constructor, a projection, a
  -- matcher. Anything without such a parent is, whoever or whatever declared it.
  let hidden (n : Name) : Bool :=
    let parent := n.getPrefix
    match env.find? n with
    | some (.ctorInfo c) => seen.contains c.induct
    | some (.recInfo r) => r.all.any seen.contains
    | _ =>
      (env.isProjectionFn n && seen.contains parent)
        || ((isGeneratedName n || isAuxiliary env n) && (parents n).any fun p => seen.contains p || p == root.name)
  return queue.filter (!hidden ·) |>.map fun n =>
    let direct := ((env.find? n).map next).getD #[]
    (n, direct.foldl (init := #[]) fun out m =>
      if m == n || hidden m || out.contains m then out else out.push m)
where
  parents : Name → List Name
    | .anonymous => []
    | .str p _ | .num p _ => p :: parents p

/-- What `root` depends on through any statement, definition or proof: the axioms, and the modules
that declare any of it. -/
def proofRestsOn (env : Environment) (root : Name) : Array Name × Array Name := Id.run do
  let mut modules : NameSet := {}
  let mut seen : NameSet := NameSet.empty.insert root
  let mut stack := #[root]
  let mut out := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    let some info := env.find? n | continue
    modules := modules.insert (moduleOf env n)
    if info matches .axiomInfo _ then out := out.push n
    let used := usedConstants info.type
      ++ ((info.value? (allowOpaque := true)).map usedConstants).getD #[]
      ++ (if let .inductInfo i := info then i.ctors.toArray else #[])
    for c in used do
      unless seen.contains c do
        seen := seen.insert c
        stack := stack.push c
  let sort (a : Array Name) := a.qsort (·.toString < ·.toString)
  return (sort out, sort modules.toArray)

/-- Where to look for `.lean` files: the path `lake env` sets, and the current directory. -/
def sourcePath : IO SearchPath := do
  let fromLake := ((← IO.getEnv "LEAN_SRC_PATH").map System.SearchPath.parse).getD []
  return (fromLake ++ [("." : System.FilePath)] : List System.FilePath)

/-- The text of `n` in its source file, if that can be found, and whether the file is newer than the
compiled library, in which case the text need not be what was compiled. -/
def sourceText? (env : Environment) (srcPath : SearchPath) (n : Name) : IO (Option (String × Bool)) := do
  let some range := declRangeExt.find? (level := .server) env n
    <|> declRangeExt.find? (level := .exported) env n | return none
  let module := moduleOf env n
  try
    let some file ← srcPath.findModuleWithExt "lean" module | return none
    let compiled ← findOLean module
    let newer := (← file.metadata).modified > (← compiled.metadata).modified
    let lines := (← IO.FS.readFile file).splitOn "\n" |>.toArray
    let text := lines.extract (range.range.pos.line - 1) range.range.endPos.line
    return if text.isEmpty then none else some ("\n".intercalate text.toList, newer)
  catch _ => return none

/-- `name : type` with the notation of `env`. -/
def showStatement (env : Environment) (n : Name) : IO String := do
  let some f ← tryMeta env (return (← PrettyPrinter.ppSignature n).fmt) | return "(could not be printed)"
  return f.pretty 100

/-- `name : type` without notation, and with the type of every numeral. To be used with a `bare`
environment, one imported without its extensions, in which no imported printer runs. -/
def showBare (bare : Environment) (n : Name) : IO String := do
  let some f ← tryMeta bare <|
      withOptions (fun o => o.setBool `pp.notation false |>.setBool `pp.fullNames true
        |>.setBool `pp.numericTypes true |>.setBool `pp.fieldNotation false
        |>.setBool `pp.funBinderTypes true) do
        return (← PrettyPrinter.ppSignature n).fmt
    | return "(could not be printed)"
  return f.pretty 100

/-- What the kernel was given for `n`, for when there is no source to show. -/
def compiledText (env : Environment) (n : Name) : IO String := do
  let head ← showStatement env n
  match env.find? n with
  | some (.inductInfo i) =>
    let ctors ← i.ctors.mapM fun c => return "  | " ++ (← showStatement env c)
    return "\n".intercalate (head :: ctors)
  | some (.defnInfo d) =>
    let body ← tryMeta env (return (← ppExpr d.value).pretty 100)
    return s!"{head} :=\n  {body.getD "(could not be printed)"}"
  | _ => return head

def kindOf (env : Environment) (n : Name) : String :=
  match env.find? n with
  | some (.axiomInfo _) => "axiom"
  | some (.opaqueInfo _) => "opaque"
  | some (.inductInfo _) => if isStructure env n then "structure" else "inductive"
  | some (.defnInfo _) => if Meta.isInstanceCore env n then "instance" else "definition"
  | some (.thmInfo _) => "theorem"
  | _ => "declaration"

def indent (s : String) (by_ : String := "    ") : String :=
  "\n".intercalate <| (s.splitOn "\n").map fun l => if l.isEmpty then l else by_ ++ l

/-- The audit of `root`: the report, and whether it holds anything that needs an explanation. -/
def audit (env bare : Environment) (sysroot : System.FilePath) (byName : Array Name) (recheckProofs : Bool)
    (root : Name) : IO (String × Bool) := do
  let some info := env.find? root | throw <| IO.userError s!"no declaration `{root}`"
  let srcPath ← sourcePath
  let sources ← provenances env sysroot byName
  let trusted := sources.filterMap fun p => if p.trusted then some p.library else none
  let impostors := sources.filter (!·.trusted)
  for p in impostors do
    IO.eprintln s!"`{p.library}` is not trusted: {p.reason}. If it is the real one, add --trust {p.library}."
  let place (n : Name) := s!"{moduleOf env n}" ++ ((declLine? env n).map (s!":{·}")).getD ""
  let deps := restsOn env trusted info
  let mut out := #[s!"Audit of {kindOf env root} `{userName root}` ({place root})", "", "STATEMENT", "",
    "  As displayed:", indent (← showStatement env root), "",
    "  Without notation:", indent (← showBare bare root), ""]
  let (axioms, modules) := proofRestsOn env root
  let toRecheck := modules.filter fun m => !trusted.contains m.getRoot
  let problems ← if recheckProofs then recheck sysroot toRecheck else pure #[]
  let count := s!"{toRecheck.size} module{if toRecheck.size == 1 then "" else "s"}"
  if !recheckProofs then
    out := out.push "PROOFS: not rechecked, because of --no-recheck" |>.push ""
  else if toRecheck.isEmpty then
    out := out.push "PROOFS: all in trusted libraries, not rechecked" |>.push ""
  else if problems.isEmpty then
    out := out.push s!"PROOFS: rechecked by leanchecker, {count}" |>.push ""
  else
    out := out.push s!"PROOFS: REJECTED by leanchecker, {problems.size} of {count}" |>.push ""
    for (m, why) in problems do
      out := out.push s!"  {m}" |>.push (indent why)
    out := out.push ""
  -- The checks, on the theorem and all it rests on.
  let decls := (#[root] ++ deps.map (·.1)).filterMap fun n => (env.find? n).map fun info =>
    { name := n, module := moduleOf env n, line := (declLine? env n).getD 0, info : Decl }
  let mut findings := #[]
  for check in allChecks do
    if auditChecks.contains check.name then findings := findings ++ (← check.run { env, decls })
  out := out.push s!"FINDINGS: {if findings.isEmpty then "none" else toString findings.size}" |>.push ""
  for f in findings do
    out := out.push s!"  {f.check}: `{userName f.decl}` ({f.module}:{f.line})" |>.push s!"    {f.message}"
  unless findings.isEmpty do out := out.push ""
  let extra := axioms.filter (!standardAxioms.contains ·)
  out := out.push s!"AXIOMS: {if axioms.isEmpty then "none" else if extra.isEmpty then "only Lean's own" else s!"{extra.size} beyond Lean's own"}" |>.push ""
  for a in axioms do
    out := out.push <| if extra.contains a then s!"  {userName a} ({place a})  <- not one of Lean's own"
      else s!"  {userName a}"
  unless axioms.isEmpty do out := out.push ""
  out := out.push (if impostors.isEmpty then "TRUSTED LIBRARIES" else "TRUSTED LIBRARIES: NOT ALL ARE WHAT THEIR NAME SAYS") |>.push ""
  for p in sources do
    out := out.push <| if p.trusted then s!"  {p.library}: {p.reason}"
      else s!"  {p.library}: NOT TRUSTED, {p.reason}"
  out := out.push ""
  let mut body := #[]
  let mut lineCount := 0
  for (n, uses) in deps do
    let (text, note) ← match ← sourceText? env srcPath n with
      | some (t, false) => pure (t, "")
      | some (t, true) => pure (t, "; the file is newer than the build, so this may not be what was compiled")
      | none => pure (← compiledText env n, "; as compiled, no source found")
    lineCount := lineCount + (text.splitOn "\n").length
    body := body.push s!"  {kindOf env n} `{userName n}` ({place n}{note})"
    unless uses.isEmpty do
      body := body.push s!"  uses {", ".intercalate (uses.toList.map (s!"`{userName ·}`"))}"
    body := body.push (indent text) |>.push ""
  if deps.isEmpty then
    out := out.push s!"TO READ: nothing beyond the statement" |>.push ""
      |>.push "  It uses only what the trusted libraries define." |>.push ""
  else
    out := out.push s!"TO READ: {deps.size} declaration{if deps.size == 1 then "" else "s"}, {lineCount} line{if lineCount == 1 then "" else "s"}" |>.push ""
      |>.push "  The statement means what it says only if these do. What the trusted libraries define is" |>.push "  not listed." |>.push ""
    out := out ++ body
  out := out.push "NOT CHECKED" |>.push ""
    |>.push "  Whether these definitions are the right ones. That takes reading them."
  return ("\n".intercalate out.toList, !findings.isEmpty || !extra.isEmpty || !problems.isEmpty || !impostors.isEmpty)

end LeanLinter
