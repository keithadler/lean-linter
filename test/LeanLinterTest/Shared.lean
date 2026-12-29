import Lean

/-!
# Terms with exponentially many nodes

Lean stores equal subterms once, so doubling a term 100 times takes 100 nodes of memory while
written out it has 2¹⁰⁰. A check that follows every path through such a term never finishes; on this
file it would hang the test. Nothing here should be reported.
-/

open Lean Elab Term

namespace Fixtures.Shared

/-- `double% f x` is `f x x`, applied to itself 100 times over. -/
elab "double% " f:term:max x:term:max : term => do
  let x ← elabTerm x none
  let f ← elabTerm f none
  synthesizeSyntheticMVarsNoPostponing
  let mut e ← instantiateMVars x
  let f ← instantiateMVars f
  for _ in [0:100] do e := mkApp2 f e e
  return e

/-- A large statement. -/
theorem large_statement (p : Prop) (h : double% And p) : double% And p := h

/-- A large value. -/
def largeValue (n : Nat) : Nat := double% Nat.add n

end Fixtures.Shared
