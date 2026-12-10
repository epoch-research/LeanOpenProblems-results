import Submission.Proof.SourceRect28
import Submission.Proof.ActualUniform28

/-! # The uniform AP estimate for the actual rectangle coefficient -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.SourceRect28

/-- The physical rectangle's coefficient family satisfies the ledger's AP estimate. -/
theorem unconditional : Ledger28.UniformAP rho 0.25 :=
  Ledger28.rho_uniformAP RichSW30.full RichLink30.actualShelves

end Erdos970.SourceRect28
