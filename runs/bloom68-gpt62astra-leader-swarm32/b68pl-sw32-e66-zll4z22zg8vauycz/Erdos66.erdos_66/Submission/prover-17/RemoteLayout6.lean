import Submission.RemoteSite6
import Submission.RollActual20

/-! # Window geometry and structural slope bounds imply negligible midremote masses -/

namespace Erdos66.Roll.RemoteMass
open Filter Finset Schedule20

/-- Final deterministic bound, parameterized by the same stage data as `World9`. -/
theorem layout_mid_mean (M : Model) {D J cap : ℕ→ℕ}
    (hsat : M.meets D J stageGood) (H : Rates M) (hD : width M =ᶠ[atTop] D)
    (hJ : Monotone J) (hk : ∀ t, M.k t=2^(J t))
    (hcap : ∀ t c, c∈M.wall t → M.k t≤cap c)
    (hnz : ∀ c, ∀ i<cap c, (M.slope c i : ZMod (M.p c)) ≠ 0)
    (hsum : ∀ c, ∀ i<cap c, ∀ j<cap c, (M.slope c i : ZMod (M.p c)) + M.slope c j ≠ 0) :
    ∀ᶠ v in atTop, ∀ n, M.N v ≤ n → n < M.N (v+1) → ∀ r ≤ v, ∀ s ≤ v, v-1 ≤ s →
      ∀ E ⊆ M.pairs n r s (fun a b => a < M.N (v-1) ∧ M.L s ≤ a ∧ n ≤ 2*b),
      (∑ e∈E, M.rate (M.key r e.1)*M.rate (M.key s e.2)) ≤ 1 := by
  refine eventual_mid_keep M hsat (sliceCharts_of_cap M hcap hnz hsum) ?_ ?_
  · filter_upwards [mid_mean_inputs H, hD] with v hv he
    rw [←he]; exact hv
  · filter_upwards [hD] with v he r hr s hs
    have hkv (t) (ht:t≤v) : M.k t ≤ 2^(J v+1) := by
      rw [hk]; exact Nat.pow_le_pow_right (by decide) ((hJ ht).trans (Nat.le_succ _))
    apply overhead_le M (hkv r hr) (hkv s hs)
    rw [←he]; simp only [Model.wall, Nat.card_Ico]
    exact (width_mono H hr).trans (Nat.le_add_right ..)

end Erdos66.Roll.RemoteMass
