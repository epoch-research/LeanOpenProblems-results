import Submission.Pencils
import Submission.LatinStability
import Submission.SeqAPI

/-! # Midpoint orders rule out a seed sequence

At these orders the predicted Latin square side length is `3 * 2 ^ j`,
strictly between consecutive powers of two by a fixed relative margin.
-/

namespace E713

open Filter Topology

/-- Host orders whose predicted Latin side length is halfway between two powers of two. -/
def midpoint (j : ℕ) : ℕ := 4 * (3 * 2 ^ j) ^ 2

theorem midpoint_tendsto : Tendsto midpoint atTop atTop := by
  apply StrictMono.tendsto_atTop
  intro i j hij
  unfold midpoint
  gcongr
  norm_num

private lemma midpoint_sqrt_ratio {m : ℕ → ℕ}
    (h : Tendsto (fun j => 4 * (m j : ℝ) / (midpoint j : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun j => Real.sqrt (m j) / (3 * (2 : ℝ) ^ j)) atTop (𝓝 1) := by
  have hsq : Tendsto (fun j => (m j : ℝ) / (3 * (2 : ℝ) ^ j) ^ 2) atTop (𝓝 1) := by
    apply h.congr
    intro j
    simp only [midpoint, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)
  simpa (disch := positivity) only [Real.sqrt_div, Real.sqrt_sq, Real.sqrt_one] using hsq.sqrt

private lemma dyadic_gap (j k : ℕ) :
    (2 : ℝ) ^ k / (3 * 2 ^ j) ≤ 2 / 3 ∨ 4 / 3 ≤ (2 : ℝ) ^ k / (3 * 2 ^ j) := by
  have hd : 0 < 3 * (2 : ℝ) ^ j := by positivity
  by_cases h : k ≤ j + 1
  · left
    apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) h
      _ = _ := by rw [pow_succ]; ring
  · right
    apply (le_div_iff₀ hd).mpr
    calc
      _ = (2 : ℝ) ^ (j + 2) := by rw [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

theorem midpoint_no_seed : ¬ HasSeedSeq midpoint := by
  rintro ⟨m, B, hm, hsize, hfree, hedges, hex⟩
  have hr : Tendsto (fun j => Pencils.edgeRatio (B j)) atTop (𝓝 1) := by
    simpa only [Pencils.edgeRatio_sqrt] using hedges
  obtain ⟨M, T, _, hM, hMratio, hclosed, hholes⟩ :=
    graph_to_latin_of_limit m B hm hfree hr hex
  have hT (j : ℕ) : ClosedPartialLatin (T j) :=
    ⟨(hclosed j).row, (hclosed j).col, (hclosed j).rect⟩
  obtain ⟨k, hk⟩ := latin_stability M T hM hT hholes
  -- Multiply the three ratios through the scales M, √m, and 3 * 2^j.
  have hprod := (hk.mul hMratio).mul (midpoint_sqrt_ratio hsize)
  have hlim : Tendsto (fun j => (2 : ℝ) ^ k j / (3 * 2 ^ j)) atTop (𝓝 1) := by
    simp only [one_mul] at hprod
    apply hprod.congr'
    filter_upwards [hM.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with j hMj hmj
    have hMpos : 0 < (M j : ℝ) := Nat.cast_pos.mpr hMj
    have hspos : 0 < Real.sqrt (m j) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hmj)
    change (2 : ℝ) ^ k j / (M j : ℝ) * ((M j : ℝ) / Real.sqrt (m j)) *
      (Real.sqrt (m j) / (3 * 2 ^ j)) = _
    rw [div_mul_div_cancel₀ hMpos.ne', div_mul_div_cancel₀ hspos.ne']
  have lo := hlim.eventually_const_lt (by norm_num : (2 : ℝ) / 3 < 1)
  have hi := hlim.eventually_lt_const (by norm_num : (1 : ℝ) < 4 / 3)
  obtain ⟨j, hjlo, hjhi⟩ := (lo.and hi).exists
  exact (dyadic_gap j (k j)).elim (not_le_of_gt hjlo) (not_le_of_gt hjhi)

end E713
