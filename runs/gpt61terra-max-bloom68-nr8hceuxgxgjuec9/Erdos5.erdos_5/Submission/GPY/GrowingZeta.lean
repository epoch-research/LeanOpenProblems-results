import Submission.GPY.ScaledZetaUniform

/-!
# Quantitative zeta-pole approximation on growing frequency boxes

This exposes the constants and scale restrictions underlying the earlier
fixed-box convergence theorem.  It uses only analyticity of the
pole-removed zeta function near one, not any global zero-free region.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators
set_option maxHeartbeats 3000000
namespace GPY.GrowingZeta
open GPY.ScaledEulerPointwise GPY.PoleRemovedBounds GPY.ScaledZetaUniform

/-- A uniform error estimate, valid also when the frequency bound `B`
grows with `L`, provided `B/L` remains in a fixed neighborhood of zero. -/
theorem scaled_zeta_ratio_quantitative (k : ℕ) :
    ∃ D r : ℝ, 0 < D ∧ 0 < r ∧ ∀ (B L : ℝ), 0 ≤ B → 0 < L →
      B / L < r → 2 * D * B ≤ L →
      ∀ (d : ℕ), d ≤ k → ∀ (s t : ℂ), 1 ≤ s.re → 1 ≤ t.re → ‖s‖ + ‖t‖ ≤ B →
        ‖scaledZetaRatio d s t L - (s * t / (s + t)) ^ d‖ ≤
          (1 + B ^ 2) ^ k * D * (B / L) := by
  obtain ⟨E, r, hE, hr, hlinear⟩ := poleRemoved_local_linear
  let D : ℝ := 1 + E + 16 * (k : ℝ) * (9 : ℝ) ^ k * E
  have hD : 0 < D := by dsimp [D]; positivity
  have hED : E ≤ D := by
    dsimp [D]
    have h := mul_nonneg (by positivity : 0 ≤ 16 * (k : ℝ) * (9 : ℝ) ^ k) hE.le
    linarith
  refine ⟨D, r, hD, hr, ?_⟩
  intro B L hB hL hrad hhalf d hd s t hs ht hst
  have hsB : ‖s‖ ≤ B := by have := norm_nonneg t; linarith
  have htB : ‖t‖ ≤ B := by have := norm_nonneg s; linarith
  have hstB : ‖s + t‖ ≤ B := (norm_add_le s t).trans hst
  have hscaled (z : ℂ) (hz : ‖z‖ ≤ B) : ‖scaled z L‖ ≤ B / L := by
    rw [norm_scaled z hL]
    exact div_le_div_of_nonneg_right hz hL.le
  have hsR := hscaled s hsB
  have htR := hscaled t htB
  have hstR := hscaled (s + t) hstB
  let u : ℝ := E * B / L
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu : u ≤ 1 / 2 := by
    dsimp [u]
    apply (div_le_iff₀ hL).2
    have hEB := mul_le_mul_of_nonneg_right hED hB
    nlinarith
  have hpole (z : ℂ) (hz : ‖scaled z L‖ ≤ B / L) :
      ‖poleRemoved (scaled z L) - 1‖ ≤ u := by
    have h := hlinear (scaled z L) (hz.trans_lt hrad)
    calc
      _ ≤ E * ‖scaled z L‖ := h
      _ ≤ E * (B / L) := mul_le_mul_of_nonneg_left hz hE.le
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
  have hmodel : ‖(s * t / (s + t)) ^ d‖ ≤ (1 + B ^ 2) ^ k :=
    norm_pole_kernel_pow_le k d hd B hB s t hs ht hst
  have hcoeff : (16 * (k : ℝ) * (9 : ℝ) ^ k) * E ≤ D := by
    dsimp [D]
    linarith
  have hq' : ‖(a / (b * c)) ^ d - 1‖ ≤ D * (B / L) := by
    calc
      _ ≤ (16 * (k : ℝ) * (9 : ℝ) ^ k) * u := hq
      _ = ((16 * (k : ℝ) * (9 : ℝ) ^ k) * E) * (B / L) := by dsimp [u]; ring
      _ ≤ D * (B / L) := mul_le_mul_of_nonneg_right hcoeff (div_nonneg hB hL.le)
  rw [heq]
  have hfactor : (s * t / (s + t)) ^ d * (a / (b * c)) ^ d -
      (s * t / (s + t)) ^ d =
      (s * t / (s + t)) ^ d * ((a / (b * c)) ^ d - 1) := by ring
  rw [hfactor, norm_mul]
  have hbound := mul_le_mul hmodel hq' (norm_nonneg _) (by positivity : 0 ≤ (1 + B ^ 2) ^ k)
  simpa only [mul_assoc] using hbound

#print axioms scaled_zeta_ratio_quantitative
end GPY.GrowingZeta
