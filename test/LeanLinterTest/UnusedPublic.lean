/-!
Fixtures for the opt-in check `unused-public`, in their own module because the other fixtures are
full of definitions nothing uses. `test/run.sh` compares them with `test/expected-opt-in.tsv`, and
checks that a default run does not report them.
-/

namespace UnusedPublicFix

/-! ## Reported -/

/-- The case that motivated the check: the source says `a * c * (1 - c / k)`, this is `k` times
that, and nothing notices. -/
def growthRhs (a c k : Int) : Int := a * c * (k - c)

/-- Recursive: its own equations are not a use of it. -/
def countdown : Nat → Nat
  | 0 => 0
  | n + 1 => countdown n

/-- Defined by well-founded recursion, which generates more auxiliary declarations. -/
def halve (n : Nat) : Nat := if h : n < 2 then 0 else 1 + halve (n - 2)
termination_by n

/-- Only the end of a chain is reported: `chainEnd` is, `chainStart` is not. -/
def chainStart (n : Nat) : Nat := n + 1
def chainEnd (n : Nat) : Nat := chainStart n

/-- A reason is required.

Unused: -/
def emptyReason : Nat := 2

/-- Saying Unused: in the middle of a line does not count. -/
def inlineReason : Nat := 3

/-! ## Not reported -/

/-- A theorem mentions it. -/
def scaledRhs (a c k : Int) : Int := a * c * (k - c)
theorem scaledRhs_zero (a k : Int) : scaledRhs a 0 k = 0 := by simp [scaledRhs]

/-- The only theorem about it is in its own namespace, which is still a use. -/
def dotted (n : Nat) : Nat := n + 2
theorem dotted.pos (n : Nat) : 0 < dotted n := Nat.succ_pos _

/-- Used in a type only. -/
def Index : Type := Nat
structure Table where
  /-- An unused field is a projection, not a definition to report. -/
  size : Index

/-- Used by an instance; the instance itself is not a candidate. -/
def defaultSize : Nat := 8
instance : Inhabited Table := ⟨⟨defaultSize⟩⟩

/-- The growth term, multiplied through by `k`.

Unused: kept for the equilibrium proofs planned next. -/
def keptOnPurpose (a c k : Int) : Int := a * c * (k - c)

/-- Used only by the compiler, through `implemented_by`. -/
def fastImpl (n : Nat) : Nat := n + n
@[implemented_by fastImpl] def slowSpec (n : Nat) : Nat := 2 * n
theorem slowSpec_zero : slowSpec 0 = 0 := rfl

/-- Called from outside Lean. -/
@[export lean_linter_test_exported] def exported (n : Nat) : Nat := n

/-- `dead-private` covers private definitions, and this one is used. -/
private def hidden : Nat := 5
theorem hidden_pos : 0 < hidden := Nat.succ_pos _

@[deprecated scaledRhs (since := "2026-01-01")]
def oldRhs (a c k : Int) : Int := a * c * (k - c)

end UnusedPublicFix
