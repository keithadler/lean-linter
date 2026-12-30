/-!
Fixtures for `fake-literal`. The fake instances are local, so that they are not also findings of
`diamond` or `duplicate-instance`, and cannot reach the other fixtures.
-/

namespace FakeLiteralFix

/-! The instance in plain sight. -/
section
local instance plainFake : OfNat Nat 1 := ⟨0⟩
/-- Reported: it says `0 = 0`. -/
theorem zero_one : 0 = 1 := rfl
/-- Reported: the statement is honest about `limit`, and `limit` is not 1. -/
def limit : Nat := 1
/-- Reported: a fake numeral in a field. -/
structure Capped where
  val : Nat
  le : val ≤ 1
/-- Reported: the body is in a definition Lean generated. -/
def countdown (n : Nat) : Nat :=
  if h : n = 0 then 1 else countdown (n / 2)
termination_by n
decreasing_by omega
/-- Not reported: only the proof uses the fake numeral. -/
theorem proof_only : 0 + 0 = 0 := (rfl : 0 + 1 = 0)
end

/-! The instance in disguise: David Budden's `0 = 1`, December 2026. Its type unfolds to
`OfNat Nat u`, and it applies only inside the namespace `sep`. -/
section
private abbrev Fibre {A : Nat → Type} {B : (∀ i, A i) → Sort u} (_ : ∀ a, B a) := A
private scoped instance sep.gap n : Inhabited (n ≠ Nat.succ n) := ⟨(Nat.succ_ne_self n).symm⟩
private local instance origin {e u : Nat} [Std.Identity (· + ·) e] [Std.Identity (· * ·) u]
    [Inhabited (e ≠ u)] : Fibre (@Lean.Grind.Semiring.mk Nat _ _ _) u := ⟨e⟩
/-- Not reported: outside the namespace, `1` is 1. -/
theorem sep : 0 ≠ 1 := (sep.gap _).default
/-- Reported, and so is `origin`, whose own type has numerals that depend on a variable. -/
theorem sep.disguised : 0 = 1 := Nat.succ.inj (Nat.succ_pred sep.symm)
end

/-! Other covered types, and an `abbrev` for one. -/
section
abbrev Count := Nat
local instance : OfNat Int 2 := ⟨3⟩
local instance : OfNat (BitVec w) 2 := ⟨BitVec.ofNat w 3⟩
local instance : OfNat UInt8 2 := ⟨3⟩
local instance : OfNat Count 2 := ⟨3⟩
theorem int_fake : (2 : Int) = 3 := rfl
theorem bitvec_fake (w : Nat) : (2 : BitVec w) = 3 := rfl
theorem uint_fake : (2 : UInt8) = 3 := rfl
local instance : OfNat (Fin 5) 2 := ⟨3⟩
local instance : OfNat Rat 2 := ⟨3⟩
theorem fin_fake : (2 : Fin 5) = 3 := rfl
theorem rat_fake : (2 : Rat) = 3 := rfl
theorem count_fake : (2 : Count) = (3 : Nat) := rfl
end

/-- Reported: whatever instance the caller supplies decides what this says. -/
theorem hyp_fake (inst : OfNat Nat (nat_lit 1)) (h : inst.ofNat = 5) :
    @OfNat.ofNat Nat (nat_lit 1) inst = 5 := h

/-! Not reported: an unusual instance that gives the right number. -/
section
local instance : OfNat Nat 7 := ⟨3 + 4⟩
local instance : OfNat Int 7 := ⟨Int.ofNat 7⟩
theorem honest_nat : 7 = 3 + 4 := rfl
/-- Not reported: numerals of `Fin` wrap around, here to 1. -/
theorem honest_fin (n : Nat) : (4 : Fin 3) = 1 ∧ (0 : Fin (n + 1)) = 0 := ⟨rfl, rfl⟩
theorem honest_rat : (7 : Rat) ≠ 8 := by decide
theorem honest_int : (7 : Int) = 3 + 4 := rfl
end

/-- Not reported: a type of its own, where `1` is free to mean something else. -/
def Multiplicity := Nat
instance oneMultiplicity : OfNat Multiplicity 1 := ⟨Nat.zero⟩
theorem own_type : (1 : Multiplicity) = Nat.zero := rfl

end FakeLiteralFix
