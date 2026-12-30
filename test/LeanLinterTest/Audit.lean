/-!
Fixtures for `--audit`: `main` against `test/expected-audit.txt`, `clean` against
`test/expected-audit-clean.txt`.
-/

namespace AuditFix

/-- Listed: a field of `State` has this type. -/
inductive Colour | red | black

/-- Listed once, not again for its constructor and projections. -/
structure State where
  score : Nat
  colour : Colour

/-- Listed: `Good` uses it, though the statement does not mention it. -/
def limit : Nat := 10

private def State.isRed (s : State) : Bool :=
  match s.colour with
  | .red => true
  | .black => false

/-- Listed, with what it uses. -/
def Good (s : State) : Prop := s.score < limit ∧ s.isRed = true

/-- Not listed: a lemma, which cannot change what a statement means. -/
theorem limit_pos : 0 < limit := by decide

/-- Listed: its value contains a proof, but `limit_pos` is still left out. -/
def bounded : { n : Nat // 0 < n } := ⟨limit, limit_pos⟩

/-- Not listed: only the proof uses it. -/
def onlyInProof : Nat := 3

axiom assumed (s : State) : Good s

local infix:50 " ≈≈ " => fun (s : State) (n : Nat) => Good s ∧ n = n + 0

/-- The notation hides `Good`, and the proof rests on an axiom. -/
theorem main (s : State) : s ≈≈ bounded.1 :=
  have _ := onlyInProof
  ⟨assumed s, rfl⟩

theorem clean (a b : Nat) : a + b = b + a := Nat.add_comm a b

end AuditFix
