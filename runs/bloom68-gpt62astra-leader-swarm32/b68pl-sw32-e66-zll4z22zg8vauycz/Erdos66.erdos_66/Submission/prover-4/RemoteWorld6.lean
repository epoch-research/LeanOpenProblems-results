import Submission.RemoteLayout6
import Submission.RollWorld9

/-! # Negligible midremote expected mass in the chosen rolling world -/

namespace Erdos66.Roll.World9
open Filter Finset

/-- A single admissible stage test forces a bounded total expected mass, uniformly in the
whole moving range of possible remote epoch pairs. The keep-filter is `M.midKeep n v s`. -/
theorem mid_mean6 {C : ℕ} {pmin : ℕ → ℕ} (w : World9 C pmin)
    (hsat : w.sat RemoteMass.stageGood) :
    ∀ᶠ v in atTop, ∀ n, w.M.N v ≤ n → n < w.M.N (v+1) →
      ∀ r ≤ v, ∀ s ≤ v, v-1 ≤ s →
      ∀ E ⊆ w.M.pairs n r s (fun a b => a < w.M.N (v-1) ∧ w.M.L s ≤ a ∧ n ≤ 2*b),
      (∑ e∈E, w.M.rate (w.M.key r e.1)*w.M.rate (w.M.key s e.2)) ≤ 1 :=
  RemoteMass.layout_mid_mean w.M hsat w.rates w.layout.eq_width w.G.round_mono w.k_eq
    (fun t _ hc => w.layout.label_le_cap (Nat.le_succ t) hc)
    (fun c _ hi => (w.fact c).nz hi) (fun c _ hi _ hj => (w.fact c).sum_nz hi hj)

end Erdos66.Roll.World9
