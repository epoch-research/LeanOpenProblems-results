import Submission.Proof.CubeBandAbel

/-! # Unsigned primary and secondary mass on the cube-to-square prime band

The parent normalization in **both** sums is `primaryUnit T`. On each
child interval `[u,v)` the primary main term is `∫ t in u..v, 1/t = log (v/u)`.
In particular the entire band `(T^(1/3), T^(1/2)]` contributes `log 2`,
whereas the secondary mass is negligible. The quantitative bounds are uniform
in `1 ≤ u ≤ v ≤ 2`, including intervals whose endpoints depend on `T`.
-/

namespace Erdos970.Research.Brun.Edge.CubeBand
open Finset Real Filter
open scoped Topology
noncomputable section

/-- Restricting the *actual* cube-to-square prime rows to `[u,v)` gives
exactly the prime band with cuts `T^(1/(v+1)) < p ≤ T^(1/(u+1))`. -/
theorem filter_band_eq_interval {T u v : ℝ} (hT : 1 < T) (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) :
    (edgeChildren T 3 2).filter (fun p => u ≤ childParam T p ∧ childParam T p < v) =
      edgeChildren T (v+1) (u+1) := by
  ext p
  rw [mem_filter, mem_edgeChildren_param_iff hT le_rfl (by norm_num : (2 : ℝ) ≤ 3), mem_interval hT hu huv]
  norm_num only at ⊢
  exact ⟨fun ⟨h, hl, hr⟩ => ⟨h.1, hl, hr⟩,
    fun ⟨h, hl, hr⟩ => ⟨⟨h, hu.trans hl, hr.trans_le hv⟩, hl, hr⟩⟩

/-- Sharp prefix-error form for actual primary units. No `v ≤ 2` assumption
is needed as long as the lower prime cut is at least two. -/
theorem primary_interval_estimate {T u v : ℝ} (hT : 1 < T) (hu : 1 ≤ u) (huv : u ≤ v)
    (hcut : 2 ≤ T ^ (1 / (v+1))) :
    |(∑ p ∈ edgeChildren T (v+1) (u+1), primaryUnit (T/p) / primaryUnit T) - log (v/u)| ≤
      (1 + 1/u) * primeReciprocalConst * (v+1) / log T := by
  have heq : (∑ p ∈ edgeChildren T (v+1) (u+1), primaryUnit (T/p) / primaryUnit T) =
      ∑ p ∈ edgeChildren T (v+1) (u+1), (1 + 1 / childParam T p) / (p : ℝ) := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨hpp, hl, _⟩ := (mem_interval hT hu huv).mp hp
    exact primaryUnit_child_ratio hT hpp (zero_lt_one.trans_le (hu.trans hl))
  rw [heq, mul_assoc (1 + 1/u), mul_div_assoc]
  exact primary_weight_interval_bound hT hu huv hcut

private theorem bottom_cut_of_eight {T v : ℝ} (hT : 8 ≤ T) (hv₀ : 0 < v+1) (hv : v ≤ 2) :
    2 ≤ T ^ (1 / (v+1)) := by
  have hc : 2 ≤ T ^ (1 / (3 : ℝ)) := by
    rw [one_div, le_rpow_inv_iff_of_pos (by norm_num) (by linarith only [hT]) (by norm_num)]
    norm_num
    exact hT
  exact hc.trans (rpow_le_rpow_of_exponent_le (by linarith only [hT])
    (one_div_le_one_div_of_le hv₀ (by linarith only [hv])))

/-- Uniform two-sided primary estimate on all subintervals of the cube band.
The error constant is absolute and does not depend on the interval length. -/
theorem primary_interval_bound {T u v : ℝ} (hT : 8 ≤ T) (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) :
    |(∑ p ∈ edgeChildren T (v+1) (u+1), primaryUnit (T/p) / primaryUnit T) - log (v/u)| ≤
      6 * primeReciprocalConst / log T := by
  have hT₁ : 1 < T := by linarith only [hT]
  have hv₀ : 0 < v+1 := by linarith only [hu, huv]
  have htest : 1 + 1/u ≤ 2 := by rw [one_div]; linarith only [inv_le_one_of_one_le₀ hu]
  refine (primary_interval_estimate hT₁ hu huv (bottom_cut_of_eight hT hv₀ hv)).trans
    (div_le_div_of_nonneg_right ?_ (log_pos hT₁).le)
  calc _ ≤ (2 * primeReciprocalConst) * 3 := mul_le_mul
         (mul_le_mul_of_nonneg_right htest primeReciprocalConst_pos.le) (by linarith only [hv])
         hv₀.le (by positivity [primeReciprocalConst_pos])
       _ = _ := by ring

/-- Each secondary ratio has an extra `1/log T` because its denominator is
primary, not secondary. -/
private theorem secondary_ratio_le {T : ℝ} {p : ℕ} (hT : 1 < T) (hp : p.Prime)
    (hv : 1 ≤ childParam T p) : secondaryUnit (T/p) / primaryUnit T ≤ (4 / log T) * (p : ℝ)⁻¹ := by
  have hL := log_pos hT
  have hid : primaryUnit T = secondaryUnit T * log T := by
    unfold primaryUnit secondaryUnit
    field_simp
  rw [hid, ← div_div, secondaryUnit_child_ratio hT hp (zero_lt_one.trans_le hv)]
  have htest : 1 + 1 / childParam T p ≤ 2 := by
    rw [one_div]; linarith only [inv_le_one_of_one_le₀ hv]
  calc _ ≤ 2 ^ 2 / (p : ℝ) / log T := div_le_div_of_nonneg_right
         (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) htest 2) p.cast_nonneg) hL.le
       _ = _ := by ring

/-- Uniform in `T` once the bottom cut is ≥ 2. Both the nonnegativity and
the saving relative to the parent *primary* unit are explicit. -/
theorem secondary_interval_estimate {T u v : ℝ} (hT : 1 < T) (hu : 1 ≤ u) (huv : u ≤ v)
    (hcut : 2 ≤ T ^ (1 / (v+1))) :
    let M := ∑ p ∈ edgeChildren T (v+1) (u+1), secondaryUnit (T/p) / primaryUnit T
    0 ≤ M ∧ M ≤ 4 * (log ((v+1)/(u+1)) + primeReciprocalConst / log 2) / log T := by
  have hT₀ := zero_lt_one.trans hT
  have hL := log_pos hT
  have h₂ := log_pos (one_lt_two : (1 : ℝ) < 2)
  have hv₀ : 0 < v+1 := by linarith only [hu, huv]
  have hscale := log_le_log zero_lt_two hcut
  rw [log_rpow hT₀, one_div_mul_eq_div, le_div_iff₀ hv₀] at hscale
  have herror : primeReciprocalConst * (v+1) / log T ≤ primeReciprocalConst / log 2 := by
    apply (div_le_div_iff₀ hL h₂).mpr
    linarith only [mul_le_mul_of_nonneg_left hscale primeReciprocalConst_pos.le]
  have habs := (abs_le.mp (prime_reciprocal_rpow_interval_bound hT (by linarith only [hu]) huv hcut)).2
  have hmass : (∑ p ∈ edgeChildren T (v+1) (u+1), (p : ℝ)⁻¹) ≤
      log ((v+1)/(u+1)) + primeReciprocalConst / log 2 := by
    unfold edgeChildren
    linarith only [habs, herror]
  constructor
  · refine sum_nonneg fun p _ => ?_
    unfold secondaryUnit primaryUnit
    positivity
  · calc _ ≤ ∑ p ∈ edgeChildren T (v+1) (u+1), (4 / log T) * (p : ℝ)⁻¹ := by
           apply sum_le_sum
           intro p hp
           obtain ⟨hpp, hl, _⟩ := (mem_interval hT hu huv).mp hp
           exact secondary_ratio_le hT hpp (hu.trans hl)
         _ = (4 / log T) * ∑ p ∈ edgeChildren T (v+1) (u+1), (p : ℝ)⁻¹ := (mul_sum ..).symm
         _ ≤ (4 / log T) * (log ((v+1)/(u+1)) + primeReciprocalConst / log 2) :=
           mul_le_mul_of_nonneg_left hmass (by positivity)
         _ = _ := by ring

/-- One absolute secondary bound for every subinterval at the same `T ≥ 8`. -/
theorem secondary_interval_bound {T u v : ℝ} (hT : 8 ≤ T) (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) :
    let M := ∑ p ∈ edgeChildren T (v+1) (u+1), secondaryUnit (T/p) / primaryUnit T
    0 ≤ M ∧ M ≤ 4 * (log (3/2) + primeReciprocalConst / log 2) / log T := by
  have hT₁ : 1 < T := by linarith only [hT]
  have hu₀ : 0 < u+1 := by linarith only [hu]
  have hv₀ : 0 < v+1 := by linarith only [hu, huv]
  obtain ⟨h₀, he⟩ := secondary_interval_estimate hT₁ hu huv (bottom_cut_of_eight hT hv₀ hv)
  refine ⟨h₀, he.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_left ?_ _) (by norm_num)) (log_pos hT₁).le)⟩
  apply log_le_log (div_pos hv₀ hu₀)
  apply (div_le_div_iff₀ hu₀ (by norm_num : (0:ℝ) < 2)).mpr
  linarith only [hu, hv]

private theorem eventually_cut {v : ℝ} (hv : 0 < v+1) :
    ∀ᶠ T : ℝ in atTop, 1 < T ∧ 2 ≤ T ^ (1 / (v+1)) :=
  (eventually_gt_atTop 1).and ((tendsto_rpow_atTop (one_div_pos.mpr hv)).eventually_ge_atTop 2)

/-- Signed-free primary mass for every fixed `[u,v)` with `1 ≤ u ≤ v`. -/
theorem primary_interval_tendsto {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    Tendsto (fun T : ℝ => ∑ p ∈ edgeChildren T (v+1) (u+1), primaryUnit (T/p) / primaryUnit T)
      atTop (𝓝 (log (v/u))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (tendsto_log_atTop.const_div_atTop
    ((1 + 1/u) * primeReciprocalConst * (v+1)))
  filter_upwards [eventually_cut (by linarith only [hu, huv] : 0 < v+1)] with T hT
  rw [dist_eq]
  exact primary_interval_estimate hT.1 hu huv hT.2

/-- Secondary units on the same prime rows, normalized by the same primary parent. -/
theorem secondary_interval_tendsto {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    Tendsto (fun T : ℝ => ∑ p ∈ edgeChildren T (v+1) (u+1), secondaryUnit (T/p) / primaryUnit T)
      atTop (𝓝 0) := by
  have he := (eventually_cut (by linarith only [hu, huv] : 0 < v+1)).mono fun _ hT =>
    secondary_interval_estimate hT.1 hu huv hT.2
  exact squeeze_zero' (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)
    (tendsto_log_atTop.const_div_atTop _)

/-- Total primary mass on `(T^(1/3), T^(1/2)]`. -/
theorem primary_tendsto :
    Tendsto (fun T : ℝ => ∑ p ∈ edgeChildren T 3 2, primaryUnit (T/p) / primaryUnit T)
      atTop (𝓝 (log 2)) := by
  simpa only [div_one, show (1:ℝ)+1 = 2 by norm_num, show (2:ℝ)+1 = 3 by norm_num] using
    primary_interval_tendsto (u := 1) le_rfl (v := 2) one_le_two

/-- Total secondary mass on `(T^(1/3), T^(1/2)]` is negligible on the primary scale. -/
theorem secondary_tendsto :
    Tendsto (fun T : ℝ => ∑ p ∈ edgeChildren T 3 2, secondaryUnit (T/p) / primaryUnit T)
      atTop (𝓝 0) := by
  simpa only [show (1:ℝ)+1 = 2 by norm_num, show (2:ℝ)+1 = 3 by norm_num] using
    secondary_interval_tendsto (u := 1) le_rfl (v := 2) one_le_two

end
end Erdos970.Research.Brun.Edge.CubeBand
