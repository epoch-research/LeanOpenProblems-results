import Submission.Proof.Supply126Cofactor
import Submission.Proof.Supply126Readout
import Submission.Proof.Supply126Period

/-! # Supply126: square-ready harmonic supply and canonical physical poles

Use `scheduled` for Extraction (2)–(3), `extraction` for arbitrary eligible
masks, and `cofactor` for the matched version with a forced defect. The
ordinary and extra sets are finsets of **numbers**. `readout`, `extra_sum`,
`period_square`, `private_square` and `raw_gain` consume those numbers.
-/
namespace Erdos970.Research.Supply126
open Finset Real Filter
open scoped Topology
noncomputable section

/-- On a compact owner band `N^v ≤ P ≤ N^w` the annulus scale has the
stated power margin. Used with any `u < (1-w)/2`, e.g. `.24 < .26`. -/
theorem owner_scale {N P v w : ℝ} (hN : 1 ≤ N) (lo : N^v ≤ P) (hi : P ≤ N^w) :
    N^((1-w)/2) ≤ sqrt (N/P) ∧ sqrt (N/P) ≤ N^((1-v)/2) := by
  have hn := zero_lt_one.trans_le hN
  have hp := (rpow_pos_of_pos hn v).trans_le lo
  have eq (y:ℝ) : N^((1-y)/2) = sqrt (N/N^y) := by
    rw [sqrt_eq_rpow,show N/N^y=N^(1-y) by rw [rpow_sub hn,rpow_one],← rpow_mul hn.le]; congr 1; ring
  constructor
  · rw [eq]; exact sqrt_le_sqrt (div_le_div_of_nonneg_left hn.le hp hi)
  · rw [eq]; exact sqrt_le_sqrt (div_le_div_of_nonneg_left hn.le (rpow_pos_of_pos hn v) lo)

/-- At a compact band strictly between cube and square every numerical
column is eventually strictly below the owner and below the prefix bound.
This does not assume that the largest prime factor is a target. -/
theorem below_owner (A : ℝ) {v w : ℝ} (hv : (1:ℝ)/3 < v) (hw : w ≤ 1/2) :
    ∀ᶠ N : ℝ in atTop, ∀ P : ℝ, N^v ≤ P → P ≤ N^w →
      2*sqrt (N/P)*(log N)^A < P ∧ 2*sqrt (N/P)*(log N)^A < sqrt N := by
  have hg : 0 < v-(1-v)/2 := by linarith only [hv]
  have small := (isLittleO_log_rpow_rpow_atTop A hg).bound (by norm_num : (0:ℝ)<1/4)
  filter_upwards [small,eventually_gt_atTop (1:ℝ)] with N h hN
  intro P lo hi
  have hn := zero_lt_one.trans hN
  simp only [Real.norm_of_nonneg (rpow_nonneg (log_pos hN).le _), Real.norm_of_nonneg (rpow_nonneg hn.le _)] at h
  have hh := mul_le_mul (owner_scale hN.le lo hi).2 h (rpow_nonneg (log_pos hN).le _) (rpow_nonneg hn.le _)
  have he : N^((1-v)/2)*((1/4)*N^(v-(1-v)/2)) = (1/4)*N^v := by
    rw [mul_left_comm,← rpow_add hn]; congr 2; ring
  rw [he] at hh
  have hd : 2*sqrt (N/P)*(log N)^A < N^v := by linarith only [hh,rpow_pos_of_pos hn v]
  exact ⟨hd.trans_le lo,(hd.trans_le lo).trans_le (hi.trans (by rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le hN.le hw))⟩

/-- Membership interface for applying the public square identities. -/
theorem combined_eligible {T D S Q P : Finset ℕ} (b : Banks T D S Q P) {r Z j : ℕ} {X W : ℝ}
    (hZ : (Z:ℝ)≤X) (hW : 1≤W) (hj : j ∈ combined T D S Q P r Z X W) :
    Squarefree j ∧ ∀ p ∈ j.primeFactors, (p:ℝ) ≤ 2*X*W := by
  have h := combined_subset b hZ hW hj
  obtain ⟨hI,sf⟩ := mem_filter.mp h
  refine ⟨sf,fun p hp => ?_⟩
  have hX := (Nat.cast_nonneg Z).trans hZ
  have hw := zero_le_one.trans hW
  exact (Nat.cast_le.mpr ((Nat.le_of_mem_primeFactors hp).trans (mem_Ioc.mp hI).2)).trans (Nat.floor_le (by positivity))

end
end Erdos970.Research.Supply126
