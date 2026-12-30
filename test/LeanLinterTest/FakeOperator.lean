/-!
Fixtures for `fake-operator`. The fake instances are local, as in `FakeLiteral.lean`.
-/

namespace FakeOperatorFix

section
local instance fakeAdd : HAdd Nat Nat Nat := ⟨fun a _ => a⟩
theorem add_fake (x : Nat) : x + 2 = x := rfl
/-- Reported: a definition that does not do what it shows. -/
def next (x : Nat) : Nat := x + 1
/-- Not reported: only the proof uses the fake operator. -/
theorem proof_only (x : Nat) : Nat.le x x := (Nat.le_refl x : Nat.le (x + 2) x)
end

section
/-- One level down: `+` itself goes through the usual `instHAdd`. -/
local instance : Mul Nat := ⟨fun a _ => a⟩
theorem times_fake (x : Nat) : x * 2 = x := rfl
end

section
local instance : LT Nat := ⟨fun _ _ => True⟩
theorem rel_fake : 5 < 3 := trivial
theorem rel_flipped : 3 > 5 := trivial
end

section
local instance : Neg Int := ⟨id⟩
local instance : NatCast Int := ⟨fun _ => .ofNat 0⟩
local instance {n : Nat} : Sub (Fin n) := ⟨fun a _ => a⟩
local instance {w : Nat} : HXor (BitVec w) (BitVec w) (BitVec w) := ⟨fun a _ => a⟩
theorem neg_fake (x : Int) : -x = x := rfl
theorem cast_fake (n : Nat) : (Nat.cast n : Int) = .ofNat 0 := rfl
theorem fin_fake {n : Nat} (a b : Fin n) : a - b = a := rfl
theorem bitvec_fake {w : Nat} (a b : BitVec w) : a ^^^ b = a := rfl
end

/-- Reported: `≤` is whatever the caller supplies. -/
theorem hyp_fake (_ : LE Nat) (h : ∀ a b : Nat, a ≤ b) : 5 ≤ 3 := h 5 3

/-! Not reported: other instances that give the usual operators. -/
section
class Ring' (α : Type u) where
  add : α → α → α
  lt : α → α → Prop
instance [Ring' α] : Add α := ⟨Ring'.add⟩
instance [Ring' α] : LT α := ⟨Ring'.lt⟩
local instance : Ring' Nat := ⟨fun a b => a.add b, Nat.lt⟩
theorem honest_ring (x : Nat) : x + 0 = x ∧ (x < x + 1) := ⟨rfl, Nat.lt_succ_self x⟩
theorem honest_mixed {w : Nat} (a : BitVec w) (b : BitVec 3) (i : Fin 4) :
    a <<< b = a <<< b.toNat ∧ i + 0 = i := ⟨rfl, by simp⟩
end

/-- Not reported: a type of its own, where `+` is free to mean something else. -/
def Tropical := Nat
instance addTropical : Add Tropical := ⟨fun a b => Nat.min a b⟩
theorem own_type (a : Tropical) : a + a = Nat.min a a := rfl

end FakeOperatorFix
