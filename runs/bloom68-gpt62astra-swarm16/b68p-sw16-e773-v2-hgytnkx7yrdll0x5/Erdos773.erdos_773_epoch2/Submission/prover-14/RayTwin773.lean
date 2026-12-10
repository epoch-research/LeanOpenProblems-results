import Submission.RayPacketCore773

/-! Two low-gcd packets, intersected on actual original nodes rather than projected lags. -/
namespace Erdos773.RayPacket
open Finset RowRays RayHost

/-- The complete finite output of packet selection, with all polynomial envelopes
collected in `K`. `v` and `v'` may differ; the selected node `z` must be identical. -/
def Twin (Y : Host) (M N K : ℕ) : Prop :=
  ∃ (d e : ℕ) (v v' : Phase) (A : Finset ℤ),
    0 < d ∧ 0 < e ∧ d.gcd e ≤ K ∧
    M^2 ≤ K*d ∧ M^2 ≤ K*e ∧ d ≤ K*M^2 ∧ e ≤ K*M^2 ∧
    N ≤ K*A.card ∧ ∀ h ∈ A, |h| ≤ 4*(N:ℤ) ∧
      ∃ z : Phase, (h,z) ∈ W Y 1 ∧
        ‖d • z - h • v‖ ≤ (K:ℝ)*(M:ℝ)^2/N ∧
        ‖e • z - h • v'‖ ≤ (K:ℝ)*(M:ℝ)^2/N

end Erdos773.RayPacket
