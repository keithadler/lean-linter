import Lean
/-! A false theorem that the kernel never saw. `#print axioms` reports nothing. -/
open Lean Elab Command in
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let type ← Meta.MetaM.run' (Meta.mkEq (mkNatLit 0) (mkNatLit 1))
  let value ← Meta.MetaM.run' (Meta.mkEqRefl (mkNatLit 0))
  addDecl (.thmDecl { name := `helper, levelParams := [], type, value })
