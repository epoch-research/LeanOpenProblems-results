import Submission.ScheduleEnvelope
import Submission.StreamCalibration
import Submission.StreamCost

/-! # Specializing sparse graph cost bounds to the growing-rank schedule -/

namespace Erdos66.ScheduledCost

open Finset Filter Erdos66.Stream

noncomputable section

variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Sliding.Chain Good F)
variable (S : ℕ → Finset ℕ) (c : ℕ → ℕ → ℕ)

/-- The dummy initial physical radix has no algebraic loss. -/
def aug (g : ℕ → ℕ) : ℕ → ℕ | 0 => 1 | i+1 => g i

/-- Translate the local capacity certificates at chain slots to the physical configuration. -/
theorem countsHyp (g : ℕ → ℕ) (hpos : ∀ j, 0 < g j)
    (hbound : ∀ j x, x ∈ S j → x < s.B j)
    (hsize : ∀ j, (S j).card ^ 2 ≤ g j ^ 2 * s.B j)
    (hpair : ∀ j n, (((S j ×ˢ S j).filter fun z => (z.1 + z.2) % s.B j = n % s.B j).card) ≤ g j) :
    CountsHyp (s.config S c) (aug g) where
  base_pos := fun j => zero_lt_one.trans (s.aug_pos j)
  mask_bounded := by
    rintro (_|j) x h
    · exact False.elim (notMem_empty _ h)
    · exact hbound j x h
  overhead_pos := by rintro (_|j); exact Nat.one_pos; exact hpos j
  size_bound := by
    rintro (_|j)
    · change (∅ : Finset ℕ).card^2 ≤ 1^2 *(s.Q 0); simp
    · exact hsize j
  pair_bound := by
    rintro (_|j) t
    · change (((∅ : Finset ℕ) ×ˢ ∅).filter _).card ≤ 1; simp
    · exact hpair j t

/-- `G` bounds the one-slot loss at a given rank. -/
def shellLoss (G : ℕ → ℕ) (r : ℕ) := G r ^ (r^2 + 1)

theorem weightLoss_le (g G : ℕ → ℕ) (hGpos : ∀ k, 1 ≤ G k) (hGmono : Monotone G)
    (hg : ∀ j, g j ≤ G (s.r j)) :
    ∀ᶠ i in atTop, weightLoss (aug g) ((s.config S c).lo (i+1)) (i+1+1) ≤ shellLoss G (s.r i) := by
  filter_upwards [s.prefix_bounds] with i h
  have hlen := h.2.2.2
  have hcard : (Ico (s.lo i+1) (i+1+1)).card ≤ (s.r i) ^ 2 + 1 := by
    rw [Nat.card_Ico]; omega
  unfold shellLoss weightLoss
  change (∏ j ∈ Ico (s.lo i+1) (i+1+1), aug g j) ≤ _
  calc
    _ ≤ ∏ _ ∈ Ico (s.lo i+1) (i+1+1), G (s.r i) := by
      apply Finset.prod_le_prod'
      rintro (_|j) hj
      · exact False.elim (Nat.not_succ_le_zero _ (mem_Ico.mp hj).1)
      · have hj' : j ≤ i := by have h := (mem_Ico.mp hj).2; omega
        exact (hg j).trans (hGmono <| s.rank_mono hj')
    _ = _ := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (hGpos _) hcard

theorem eventually_envelope (g G : ℕ → ℕ) (hGpos : ∀ k, 1 ≤ G k) (hGmono : Monotone G)
    (hg : ∀ j, g j ≤ G (s.r j)) (hF : ∀ k, (shellLoss G k : ℝ) ≤ F k) :
    ∀ᶠ i in atTop, Cost.Envelope (s.config S c) (aug g) (i+1) (s.X i) := by
  filter_upwards [weightLoss_le s S c g G hGpos hGmono hg, s.prefix_bounds, s.log_period_ratio,
    s.log_end_le_exp] with i hW hl hh hend
  constructor
  · exact (s.Xpos i).le
  · have h := ((Nat.cast_le.mpr hW).trans (hF (s.r i))).trans (s.dom i)
    change _ ≤ s.X i at h
    exact h.trans (by linarith only [Real.add_one_le_exp (4*s.X i),s.Xpos i])
  · simpa only [Cost.Q, Sliding.Chain.config,s.place_succ,Sliding.Chain.L] using hend
  · have hq := (s.bound i).2
    exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (zero_lt_one.trans (s.posB i)))).mp hq
  · change Real.exp (192 * _) ≤ (place s.augB (s.lo i + 1) : ℝ)
    rw [s.place_succ]
    exact (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (zero_lt_one.trans (s.posQ _)))).mp hl.1
  · simpa only [Cost.Q,Sliding.Chain.config,s.place_succ] using hh

theorem theta_admissible (C : Configuration) (i : ℕ) : Cost.admissible C i (StreamCal.theta C i) := by
  unfold Cost.admissible StreamCal.theta Cost.Q
  exact (Real.sq_sqrt (div_nonneg (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).le

end
end Erdos66.ScheduledCost
