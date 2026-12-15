import Submission.GPY.PoleRemovedBounds

/-!
# Uniform zeta-pole approximation on scaled compact boxes

On bounded boxes whose real parts stay at least `1`, the scaled zeta ratio
differs from its GPY rational pole kernel by `O(1/L)`, uniformly for all
degrees up to a fixed `k`.  This uses only the analyticity of the pole-removed
zeta function near `1`, not a global zero-free region.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators
set_option maxHeartbeats 5000000
namespace GPY.ScaledZetaUniform
open GPY.ScaledEulerPointwise GPY.PoleRemovedBounds

/-- Scaling by a positive real divides the norm by that real. -/
theorem norm_scaled (z : ℂ) {L : ℝ} (hL : 0 < L) : ‖scaled z L‖ = ‖z‖ / L := by
  rw [scaled, norm_div, Complex.norm_of_nonneg hL.le]

/-- The GPY rational pole kernel is uniformly bounded on any bounded box
whose two real parts are at least one. -/
theorem norm_pole_kernel_pow_le (k d : ℕ) (hd : d ≤ k) (B : ℝ) (hB : 0 ≤ B)
    (s t : ℂ) (hs : 1 ≤ s.re) (ht : 1 ≤ t.re) (hst : ‖s‖ + ‖t‖ ≤ B) :
    ‖(s * t / (s + t)) ^ d‖ ≤ (1 + B ^ 2) ^ k := by
  have hsB : ‖s‖ ≤ B := by have := norm_nonneg t; linarith
  have htB : ‖t‖ ≤ B := by have := norm_nonneg s; linarith
  have hden : 1 ≤ ‖s + t‖ := by
    have h := Complex.abs_re_le_norm (s + t)
    have hre : 0 ≤ (s + t).re := by simp; linarith
    rw [abs_of_nonneg hre] at h
    simp only [Complex.add_re] at h
    linarith
  have hnum : ‖s‖ * ‖t‖ ≤ B ^ 2 := by
    have h := mul_le_mul hsB htB (norm_nonneg t) hB
    nlinarith
  have hq : ‖s * t / (s + t)‖ ≤ 1 + B ^ 2 := by
    rw [norm_div, norm_mul]
    have h := div_le_self (mul_nonneg (norm_nonneg s) (norm_nonneg t)) hden
    linarith
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hq d).trans
    (pow_le_pow_right₀ (by nlinarith [sq_nonneg B]) hd)

/-- Uniform `O(1/L)` approximation of the scaled zeta ratio by its rational
pole kernel, for bounded frequencies and all effective degrees at most `k`. -/
theorem scaled_zeta_ratio_uniform (k : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (d : ℕ), d ≤ k → ∀ (s t : ℂ), 1 ≤ s.re → 1 ≤ t.re →
        ‖s‖ + ‖t‖ ≤ B →
        ‖scaledZetaRatio d s t L - (s * t / (s + t)) ^ d‖ ≤ C / L := by
  obtain ⟨D, r, hD, hr, hlinear⟩ := poleRemoved_local_linear
  let M : ℝ := (1 + B ^ 2) ^ k
  let C : ℝ := M * (16 * (k : ℝ) * (9 : ℝ) ^ k) * (D * B)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop (max 1 (B / r)),
    eventually_ge_atTop (2 * D * B)] with L hLbig hLhalf d hd s t hs ht hst
  have hL : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hLbig))
  have hsB : ‖s‖ ≤ B := by have := norm_nonneg t; linarith
  have htB : ‖t‖ ≤ B := by have := norm_nonneg s; linarith
  have hstB : ‖s + t‖ ≤ B := (norm_add_le s t).trans hst
  have hrad : B / L < r := by
    apply (div_lt_iff₀ hL).2
    have hbr : B / r < L := lt_of_le_of_lt (le_max_right _ _) hLbig
    have := (div_lt_iff₀ hr).mp hbr
    nlinarith
  have hscaled (z : ℂ) (hz : ‖z‖ ≤ B) : ‖scaled z L‖ ≤ B / L := by
    rw [norm_scaled z hL]
    exact div_le_div_of_nonneg_right hz hL.le
  have hsR := hscaled s hsB
  have htR := hscaled t htB
  have hstR := hscaled (s + t) hstB
  let u : ℝ := D * B / L
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu : u ≤ 1 / 2 := by
    dsimp [u]
    apply (div_le_iff₀ hL).2
    nlinarith
  have hpole (z : ℂ) (hz : ‖scaled z L‖ ≤ B / L) :
      ‖poleRemoved (scaled z L) - 1‖ ≤ u := by
    have h := hlinear (scaled z L) (hz.trans_lt hrad)
    calc
      _ ≤ D * ‖scaled z L‖ := h
      _ ≤ D * (B / L) := mul_le_mul_of_nonneg_left hz hD.le
      _ = u := by dsimp [u]; ring
  let a : ℂ := poleRemoved (scaled (s + t) L)
  let b : ℂ := poleRemoved (scaled s L)
  let c : ℂ := poleRemoved (scaled t L)
  have hq := norm_ratio_pow_sub_one_le k d hd a b c u hu0 hu
    (hpole (s + t) hstR) (hpole s hsR) (hpole t htR)
  have heq : scaledZetaRatio d s t L =
      (s * t / (s + t)) ^ d * (a / (b * c)) ^ d := by
    rw [scaledZetaRatio_eq d (by linarith : 0 < s.re) (by linarith : 0 < t.re) hL]
    simp only [a, b, c, div_pow, mul_pow]
  have hmodel : ‖(s * t / (s + t)) ^ d‖ ≤ M :=
    norm_pole_kernel_pow_le k d hd B hB s t hs ht hst
  have hvar : ‖scaledZetaRatio d s t L - (s * t / (s + t)) ^ d‖ ≤
      M * ((16 * (k : ℝ) * (9 : ℝ) ^ k) * u) := by
    rw [heq]
    have hfactor : (s * t / (s + t)) ^ d * (a / (b * c)) ^ d -
        (s * t / (s + t)) ^ d =
        (s * t / (s + t)) ^ d * ((a / (b * c)) ^ d - 1) := by ring
    rw [hfactor, norm_mul]
    exact mul_le_mul hmodel hq (norm_nonneg _) hM
  calc
    _ ≤ M * ((16 * (k : ℝ) * (9 : ℝ) ^ k) * u) := hvar
    _ = C / L := by dsimp [C, u]; ring

#print axioms norm_scaled
#print axioms norm_pole_kernel_pow_le
#print axioms scaled_zeta_ratio_uniform
end GPY.ScaledZetaUniform
