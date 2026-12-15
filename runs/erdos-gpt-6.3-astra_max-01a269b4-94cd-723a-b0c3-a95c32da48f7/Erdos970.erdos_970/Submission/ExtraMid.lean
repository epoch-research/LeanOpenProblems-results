import Submission.ExtraDef
import Submission.PrEst

/-!
# Total cost of the medium primes

The endpoints of the medium range have logarithms differing by at most
`3 * log (log X)` for large `X`. The reciprocal-prime estimate therefore
saves a factor `log (log X) / log X` when summing the column bounds.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Finset Filter

private lemma medium_reciprocal : ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ X : ℝ in atTop,
    ∑ p ∈ medium X, 1 / (p:ℝ) ≤ D * log (log X) / log X := by
  obtain ⟨C, hC, hr⟩ := PrEst.reciprocal_pr
  refine ⟨4 * (3 + C), by linarith, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 1)]
    with X hX hL he
  change 1 ≤ log (log X) at he
  have hL' : 0 < log X := by linarith
  let a := √X / 2
  let b := edge X
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hla : log a = log X / 2 - log 2 := by
    dsimp [a]
    rw [log_div (by positivity) (by norm_num), log_sqrt hX.le]
  have hlb : log b = log X / 2 + 2 * log (log X) := by
    dsimp [b, edge]
    rw [log_mul (by positivity) (by positivity), log_sqrt hX.le, log_pow, Nat.cast_ofNat]
  have h2 : log 2 ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ha' : log X / 4 ≤ log a := by linarith only [hla, hL, h2]
  have hpa : 0 < log a := lt_of_lt_of_le (by positivity) ha'
  have ha : 1 < a := (log_pos_iff ha0.le).mp hpa
  have hab : a ≤ b := by
    dsimp [a, b, edge]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hL]) (sqrt_nonneg _)
  have hpb := log_pos (ha.trans_le hab)
  have hs := (abs_le.mp (hr a b ha hab)).2
  have hd : log (log b) - log (log a) ≤ (log b - log a) / log a := by
    rw [← log_div hpb.ne' hpa.ne', sub_div, div_self hpa.ne']
    exact log_le_sub_one_of_pos (by positivity)
  have hC0 : 0 ≤ C := by linarith only [hC]
  have he0 : 0 ≤ log (log X) := by linarith only [he]
  have hnum : log b - log a + C ≤ (3 + C) * log (log X) := by
    linarith only [hla, hlb, h2, he, le_mul_of_one_le_right hC0 he]
  calc
    _ ≤ ∑ p ∈ pr a b, 1 / (p:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
    _ ≤ (log b - log a + C) / log a := by rw [add_div]; linarith only [hs, hd]
    _ ≤ (3 + C) * log (log X) / log a := div_le_div_of_nonneg_right hnum hpa.le
    _ ≤ (3 + C) * log (log X) / (log X / 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ha'
    _ = _ := by ring

/-- Sum the uniform column estimate over the medium primes. -/
theorem medium_cost (hm : MediumColumn) : MediumCost := by
  obtain ⟨D, hD, hr⟩ := medium_reciprocal
  refine ⟨24 * D, by linarith, ?_⟩
  unfold MediumColumn at hm
  filter_upwards [hm, hr, eventually_gt_atTop (1:ℝ)] with X hc hs hX
  intro a
  have hx : 0 < X := by linarith
  have hL := log_pos hX
  calc
    _ ≤ ∑ p ∈ medium X, (24 * X / log X) * (1 / (p:ℝ)) := sum_le_sum (hc a)
    _ = (24 * X / log X) * ∑ p ∈ medium X, 1 / (p:ℝ) := by rw [Finset.mul_sum]
    _ ≤ (24 * X / log X) * (D * log (log X) / log X) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

end E970
