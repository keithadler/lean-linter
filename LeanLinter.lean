import LeanLinter.Basic
import LeanLinter.Checks.Mislabel
import LeanLinter.Checks.Namespace
import LeanLinter.Checks.NameShape
import LeanLinter.Checks.Docs
import LeanLinter.Checks.Deprecation
import LeanLinter.Checks.Duplicates
import LeanLinter.Checks.DuplicateDef
import LeanLinter.Checks.NearDuplicateDef
import LeanLinter.Checks.DeadPrivate
import LeanLinter.Checks.Operations
import LeanLinter.Checks.DocShape
import LeanLinter.Checks.Vacuous
import LeanLinter.Checks.Universe
import LeanLinter.Checks.Trust
import LeanLinter.Checks.Diamond
import LeanLinter.Checks.FakeLiteral
import LeanLinter.Checks.FakeOperator
import LeanLinter.Checks.ProofClone
import LeanLinter.Checks.UnusedPublic

/-!
# lean-linter

Linters that read a compiled Lean environment and report what the type checker cannot see:
names and docstrings that disagree with statements, references and deprecations that lead
nowhere, things stated twice, and private code nothing uses. See `README.md`.
-/

namespace LeanLinter

/-- The version of lean-linter. -/
def version : String := "0.9.0"

/-- Every check, in the order they run and are reported. Those marked `optIn` run only when
`--checks` names them. -/
def allChecks : List Check :=
  [mislabelCheck, namespaceCheck, nameShapeCheck, docMislabelCheck, docRefsCheck, deprecationCheck,
   duplicateCheck, duplicateSymCheck, duplicateInstanceCheck, duplicateDefCheck, nearDuplicateDefCheck,
   deadPrivateCheck, opMismatchCheck, docIffCheck, vacuousCheck, universeCheck, trustCheck, diamondCheck, fakeLiteralCheck, fakeOperatorCheck,
   proofCloneCheck, proofVariantCheck,
   unusedPublicCheck]

end LeanLinter
