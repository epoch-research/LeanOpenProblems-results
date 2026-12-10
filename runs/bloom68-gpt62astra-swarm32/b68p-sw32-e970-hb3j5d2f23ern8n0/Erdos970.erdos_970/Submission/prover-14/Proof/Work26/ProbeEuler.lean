import Submission.Proof.Work26.ProbeBrun
import Submission.Proof.W9.Euler9

/-! Transfer the Euler-product bound to the rational probe's local Brun volume. -/

namespace Erdos970.RationalProbe

theorem volume_eq (v : ℕ) (S : Finset ℕ) :
    LocalBrun6.volume (g v) S = W9.V v S := by
  unfold LocalBrun6.volume W9.V
  exact Finset.prod_congr rfl fun _ _ => by simp only [g, W9.g, one_div]

theorem volume_lb {z v X : ℕ} {u a : ℤ} {S : Finset ℕ}
    (h₂ : 2 ≤ z) (hz : z ≤ X) (hS : S ⊆ smallOff z v u a) :
    (Real.exp (-6) / 3) / Real.log X ≤ LocalBrun6.volume (g v) S := by
  rw [volume_eq]
  exact W9.V_lower_log X v S (h₂.trans hz)
    (fun _ hp => Nat.mem_primesLE.mpr ⟨(smallOff_le (hS hp)).trans hz, smallOff_prime (hS hp)⟩)
    (fun hv hp => two_notMem_smallOff hv (hS hp))

end Erdos970.RationalProbe
