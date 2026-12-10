import Submission.Proof.MidRows1
import Submission.Proof.RoughBins10
import Submission.Proof.NaturalMass10
/-! Unconditional arithmetic specialization of the medium-row price. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace MidUse1
theorem middle (N K : ℕ) (hN : 100 ≤ N) (hK : 499 ≤ K) : MidRows1.Uniform N K :=
  MidRows1.uniform Erdos970.Rough10.squarefree_bins (@Erdos970.Long10.power_bin) N K hN hK
end MidUse1
