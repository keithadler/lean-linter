import Std.Tactic.BVDecide

/-!
One example of every problem `lean-linter` reports, and a correct twin of each that it must not
report. `test/run.sh` checks the output against `test/expected.tsv`.
-/

namespace Fixtures

universe u

/-! ## `mislabel` -/

def fooLeft (n : Nat) : Nat := n
def fooRight (n : Nat) : Nat := n + 1

/-- Copied from `fooRight_zero` and never renamed: it is about `fooRight`. -/
theorem fooLeft_eq (n : Nat) : fooRight n = n + 1 := rfl
theorem fooRight_zero : fooRight 0 = 1 := rfl

/-! ## `namespace` -/

structure Box8 where x : Nat
structure Box16 where x : Nat

theorem Box16.x_self (b : Box8) : b.x = b.x := rfl
theorem Box8.x_add_zero (b : Box8) : b.x + 0 = b.x := rfl

/-! ## `name-shape` -/

def F (n : Nat) : Nat := n

theorem F_injective : Function.Surjective F := fun b => ⟨b, rfl⟩
theorem F_surjective : Function.Surjective F := fun b => ⟨b, rfl⟩
theorem le_self_add_three_iff (n : Nat) : n ≤ n + 3 := by omega
theorem le_self_succ_lt (n : Nat) : n ≤ n + 1 := Nat.le_succ n
theorem self_lt_succ_lt (n : Nat) : n < n + 1 := Nat.lt_succ_self n

/-! ## `doc-mislabel` -/

/-- `F` is injective. -/
theorem F_surj : Function.Surjective F := fun b => ⟨b, rfl⟩
/-- `F` is surjective. -/
theorem F_surj' : Function.Surjective F := fun b => ⟨b, rfl⟩

/-! ## `doc-refs` -/

/-- Follows from `Fixtures.no_such_lemma_here`; see also `Fixtures.F_surjective`. -/
theorem docref_demo : 0 < 1 := Nat.zero_lt_one

/-! ## `deprecation` -/

theorem dep_new : 0 < 2 := Nat.zero_lt_succ 1
@[deprecated dep_new (since := "2026-01-01")] theorem dep_mid : True := trivial
@[deprecated dep_mid (since := "2026-01-01")] theorem dep_old : True := trivial

/-! ## `duplicate` and `duplicate-sym` -/

theorem dup_a (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem dup_b (x y : Nat) : x + y = y + x := by omega
theorem sym_a (a : Nat) : a + 0 = a := Nat.add_zero a
theorem sym_b (a : Nat) : a = a + 0 := by omega
/-- Not a duplicate: proved from `dup_a`, as an alias would be. -/
theorem dup_c (a b : Nat) : a + b = b + a := dup_a a b

/-! ## `duplicate-instance` -/

class Pointed (α : Type u) where pt : α
instance pointedNatA : Pointed Nat := ⟨0⟩
instance pointedNatB : Pointed Nat := ⟨1⟩
instance pointedBool : Pointed Bool := ⟨true⟩

/-! ## `duplicate-def` -/

namespace CopyA
def weight (t : Nat) (p : Nat × Nat) : Nat := p.1 + t * p.2
/-- Uses a copied definition, so it is a copy only once `weight` is recognized as one. -/
def heavier (t : Nat) (p q : Nat × Nat) : Prop := weight t p < weight t q
/-- Has a matcher of its own. -/
def pick : Nat ⊕ Nat → Nat → Nat
  | .inl a, b => a * b + 1
  | .inr a, b => a + b * 2
/-- Recursive. -/
def total : List Nat → Nat
  | [] => 0
  | a :: l => a * a + total l
theorem weight_zero (p : Nat × Nat) : weight 0 p = p.1 := by simp [weight]
/-- A type synonym; `CopyB.Tag` is another, on purpose. -/
def Tag (α : Type u) : Type u := α × (Nat → α × Nat)
theorem tag_ext (a b : Tag Nat) (h : a.1 = b.1) (h' : a.2 = b.2) : a = b := Prod.ext h h'
end CopyA

namespace CopyB
def weight (s : Nat) (q : Nat × Nat) : Nat := q.1 + s * q.2
def heavier (t : Nat) (p q : Nat × Nat) : Prop := weight t p < weight t q
def pick : Nat ⊕ Nat → Nat → Nat
  | .inl a, b => a * b + 1
  | .inr a, b => a + b * 2
def total : List Nat → Nat
  | [] => 0
  | a :: l => a * a + total l
theorem weight_at_zero (p : Nat × Nat) : weight 0 p = p.1 := by simp [weight]
/-- Not reported: a definition of a type. -/
def Tag (α : Type u) : Type u := α × (Nat → α × Nat)
/-- Not reported: about a different type from `CopyA.tag_ext`. -/
theorem tag_ext (a b : Tag Nat) (h : a.1 = b.1) (h' : a.2 = b.2) : a = b := Prod.ext h h'
/-- Not reported: a different formula. -/
def weight' (t : Nat) (p : Nat × Nat) : Nat := p.2 + t * p.1
/-- Not reported: defined from the original. -/
def weightAlias (t : Nat) (p : Nat × Nat) : Nat := CopyA.weight t p
/-- Not reported: these are the same number, which says nothing about what it is for. -/
def maxDepth : Nat := 65536
def maxWidth : Nat := 65536
end CopyB

/-! ## `near-duplicate-def` -/

namespace Plain
def step (a n : Nat) : Nat := a * n + 7
def walk (a n : Nat) (start : Nat) : Nat := step a n + start * step a (n + 1)
/-- Recursive, so its body is in a definition Lean generated. -/
def path (a : Nat) : Nat → List Nat
  | 0 => [step a 0]
  | n + 1 => step a n :: path a n
def sum (a : Nat) (l : List Nat) : Nat := go l (a + 1)
where go : List Nat → Nat → Nat
  | [], acc => acc
  | x :: l, acc => go l (acc + x)
end Plain

namespace Rooted
/-- Not reported: it does something of its own with `r`. -/
def step (a r n : Nat) : Nat := (a + r) * n + 7
/-- `Plain.walk`, with `r` passed along. -/
def walk (a r n : Nat) (start : Nat) : Nat := step a r n + start * step a r (n + 1)
def path (a r : Nat) : Nat → List Nat
  | 0 => [step a r 0]
  | n + 1 => step a r n :: path a r n
/-- `Plain.walk`, with `r` passed along and a hypothesis about it. -/
def walkPos (a r n : Nat) (_h : 0 < r) (start : Nat) : Nat := step a r n + start * step a r (n + 1)
/-- Not reported: the arguments are the other way round. -/
def walkBack (a r n : Nat) (start : Nat) : Nat := step a r (n + 1) + start * step a r n
/-- Not reported: a use of `Plain.walk`, not a copy. -/
def walkFrom (a r n : Nat) (start : Nat) : Nat := Plain.walk a n start + step a r n
/-- Not reported: the helper has the same name and does something else. -/
def sum (a r : Nat) (l : List Nat) : Nat := go r l (a + 1)
where go (r : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | x :: l, acc => go r l (acc * x + r)
end Rooted

/-- Not reported, here and below: the two are alike only in being mostly proofs. -/
def boundedA (a : Nat) : { n : Nat // a ≤ n ∧ 0 ≤ n } :=
  ⟨a, And.intro (Nat.le_refl a) (Nat.zero_le a)⟩
def boundedB (a b : Nat) (_h : b ≤ a) : { n : Nat // a ≤ n ∧ 0 ≤ n } :=
  ⟨a, And.intro (Nat.le_trans (Nat.le_refl a) (Nat.le_refl a)) (Nat.zero_le a)⟩

/-! ## `dead-private` -/

private theorem unused_helper : 1 + 1 = 2 := rfl
private theorem used_helper : 2 + 2 = 4 := rfl
theorem uses_helper : 2 + 2 = 4 := used_helper

/-! ## `op-mismatch` -/

theorem swapped_mul_law (a b c : Nat) : a + b + c = c + b + a := by omega
theorem swapped_add_law (a b c : Nat) : a + b + c = b + a + c := by omega

/-! ## `vacuous` -/

theorem vac_stmt : True := trivial
theorem clash_hyps (p : Prop) (h : p) (h' : ¬p) : 1 = 2 := absurd h h'
theorem ok_hyps (p q : Prop) (h : p) (h' : q) : p ∧ q := ⟨h, h'⟩

/-! ## `universe` -/

theorem restricted_univ {α : Type} (a : α) : Nonempty α := ⟨a⟩
theorem general_univ {α : Type u} (a : α) : Nonempty α := ⟨a⟩

/-! ## `doc-iff` -/

/-- A number is positive if and only if it is nonzero. -/
theorem doc_iff_demo (n : Nat) (h : 0 < n) : n ≠ 0 := by omega
/-- A number is positive if and only if it is nonzero. -/
theorem doc_iff_ok (n : Nat) : 0 < n ↔ n ≠ 0 := by omega

/-! ## `trust` -/

axiom ax_demo : 0 < 1
theorem sorry_demo : 3 + 3 = 6 := sorry
theorem native_demo : 10 + 10 = 20 := by native_decide
theorem bv_demo (x y : BitVec 8) : x + y = (x ^^^ y) + 2 * (x &&& y) := by bv_decide
theorem trust_ok : 4 + 4 = 8 := by omega

/-! ## `diamond` -/

class Wit (α : Type u) where w : Nat
instance witBoolA : Wit Bool := ⟨0⟩
instance witBoolB : Wit Bool := ⟨1⟩
instance witNatA : Wit Nat := ⟨5⟩
instance witNatB : Wit Nat := ⟨5⟩

/-! ## Regressions: lemmas that look wrong to a name-based check but are right
Found by running the linter on FloatLib, where each was a false positive. -/

namespace ParityFix
def Even (n : Nat) : Prop := n % 2 = 0
def Odd (n : Nat) : Prop := n % 2 = 1
/-- Not reported: `¬Even n` says `n` is odd, so the name is right. -/
theorem round_half_odd (n : Nat) (_h : ¬Even n) : n + 0 = n := rfl
/-- Reported: the name says `odd`, the hypothesis is `Even` itself. -/
theorem wrong_odd (n : Nat) (_h : Even n) : n + 0 = n := rfl
end ParityFix

/-- Not reported: `n + 1 ≤ m` is how `n < m` is written on `Nat`. -/
theorem succ_form_lt (n m : Nat) (h : n < m) : n + 1 ≤ m := h
/-- Not reported: `pos` after `mono` says "on the positives", not "strictly". -/
theorem step_mono_pos (a b : Nat) (h : a ≤ b) : a ≤ b := h

/-- `my_param` is the hypothesis; it is the lemma's own parameter, not a missing declaration. -/
theorem doc_param_ok (my_param : 0 < 5) : 0 < 5 := my_param
/-- Marked with `implemented_by` elsewhere: an attribute, not a missing declaration. -/
theorem doc_attr_ok : 0 < 7 := by omega

/-! ## `proof-clone` -/

/-- Copied below with an unused hypothesis added, so the statements differ and the proofs do not. -/
theorem clone_a (a b c d : Nat) (h : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d + 0 + 1 + 1 :=
  Nat.le_trans (Nat.add_le_add h h2)
    (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _).symm) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)))
theorem clone_b (a b c d : Nat) (h : a ≤ b) (h2 : c ≤ d) (_h3 : True) : a + c ≤ b + d + 0 + 1 + 1 :=
  Nat.le_trans (Nat.add_le_add h h2)
    (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _).symm) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)))
/-- Reported as `proof-clone`: the same proof as `clone_a`, under a name that is not one word away. -/
theorem copied_elsewhere_far (a b c d : Nat) (h : a ≤ b) (h2 : c ≤ d) (_h3 : 0 = 0) : a + c ≤ b + d + 0 + 1 + 1 :=
  Nat.le_trans (Nat.add_le_add h h2)
    (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _).symm) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)))
/-- Reported as `proof-variant`: the names differ in one word, as in a family written on purpose. -/
theorem family_left (a b c d : Nat) (h : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d + 1 + 0 + 1 :=
  Nat.le_trans (Nat.add_le_add h h2)
    (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _).symm) (Nat.le_succ _)))
theorem family_right (a b c d : Nat) (h : a ≤ b) (h2 : c ≤ d) (_h3 : 0 = 0) : a + c ≤ b + d + 1 + 0 + 1 :=
  Nat.le_trans (Nat.add_le_add h h2)
    (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _).symm) (Nat.le_succ _)))
/-- Not reported: a different argument. -/
theorem clone_other (a b c d : Nat) (h : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d + 1 :=
  Nat.le_succ_of_le (Nat.add_le_add h h2)

end Fixtures
