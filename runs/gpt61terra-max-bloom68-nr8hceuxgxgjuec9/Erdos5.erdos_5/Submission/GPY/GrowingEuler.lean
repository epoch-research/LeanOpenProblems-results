import Submission.GPY.GrowingZeta
import Submission.GPY.UniformNearOrigin

/-!
# Quantitative Euler-product variation for growing frequency boxes

The logarithmic-window Euler products admit a uniform explicit bound whose
dependence on the scaled frequency radius remains visible.  This will allow
frequency boxes that grow slowly with the logarithmic sieve level.  The
result is elementary and does not assert a local divisor-sum asymptotic.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.GrowingEuler
open GPY.ScaleBounds GPY.LogWindowBounds GPY.UniformEulerVariation GPY.UniformEulerProduct
open GPY.ScaledEulerPointwise GPY.SingularConvergence

/-- A scale-uniform bound for the explicit product-variation majorant,
with linear dependence on an arbitrary (possibly growing) frequency bound. -/
theorem variation_majorant_log_bound
    (A Cprod Cvar Cprime Ctail : ℝ) (m : ℕ)
    (hA : 0 ≤ A) (hCprod : 0 ≤ Cprod) (hCvar : 0 ≤ Cvar)
    (hCprime : 0 ≤ Cprime) (hCtail : 0 ≤ Ctail) :
    ∃ D : ℝ, 0 < D ∧ ∀ (B L : ℝ), 0 ≤ B → 1 ≤ L →
      ∀ H : ℕ, (H : ℝ) ≤ A * L →
        (Cprod * logScale H ^ m) ^ 2 *
          (Cvar * (B / L) * (Real.log (cutoff A L : ℝ) + Cprime) +
            Ctail / (cutoff A L : ℝ)) ≤
          D * (B + 1) * ((1 + Real.log L) ^ (2 * m + 1) / L) := by
  let W : ℝ := 1 + Real.log (A + 4)
  let Z : ℝ := W + Cprime
  let Q : ℝ := (Cprod * W ^ m) ^ 2
  let D : ℝ := 1 + Q * (Cvar * Z + Ctail + 1)
  have hW : 1 ≤ W := by
    dsimp [W]
    have h := Real.log_nonneg (show 1 ≤ A + 4 by linarith)
    linarith
  have hZ : 0 ≤ Z := by dsimp [Z]; linarith
  have hQ : 0 ≤ Q := sq_nonneg _
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro B L hB hL H hH
  let F : ℝ := 1 + Real.log L
  let T : ℕ := cutoff A L
  have hL0 : 0 < L := by linarith
  have hF : 1 ≤ F := by dsimp [F]; linarith [Real.log_nonneg hL]
  have hF0 : 0 ≤ F := by linarith
  obtain ⟨hT2, hLT, hAT, hTupper⟩ := cutoff_properties A L hA hL
  have hT0 : (0 : ℝ) < T := by dsimp [T]; exact_mod_cast (show 0 < cutoff A L by omega)
  obtain ⟨hwindow, hlogT⟩ := log_window_le A L hA hL H hH
  have hscale : logScale H ≤ W * F := by simpa only [W, F] using hwindow
  have hscale0 : 0 ≤ logScale H := le_trans (by norm_num) (logScale_ge_one H)
  have hscaleB : (Cprod * logScale H ^ m) ^ 2 ≤ Q * F ^ (2 * m) := by
    have hp := pow_le_pow_left₀ hscale0 hscale m
    have hc := mul_le_mul_of_nonneg_left hp hCprod
    have hc0 : 0 ≤ Cprod * logScale H ^ m := mul_nonneg hCprod (pow_nonneg hscale0 _)
    have hsquare := pow_le_pow_left₀ hc0 hc 2
    calc
      _ ≤ (Cprod * (W * F) ^ m) ^ 2 := hsquare
      _ = Q * F ^ (2 * m) := by
        dsimp [Q]
        simp only [mul_pow, ← pow_mul, Nat.mul_comm 2 m]
        ring
  have hlogbound : Real.log (T : ℝ) + Cprime ≤ Z * F := by
    dsimp [T, Z, W, F] at *
    nlinarith [mul_nonneg (Real.log_nonneg (show 1 ≤ A + 4 by linarith))
      (Real.log_nonneg hL)]
  have hlog0 : 0 ≤ Real.log (T : ℝ) + Cprime := by
    have h := Real.log_natCast_nonneg T
    linarith
  have hinner0 : 0 ≤ Cvar * (B / L) * (Real.log (T : ℝ) + Cprime) + Ctail / (T : ℝ) := by
    positivity
  have hfirst : Cvar * (B / L) * (Real.log (T : ℝ) + Cprime) ≤
      (Cvar * B * Z) * (F / L) := by
    have hh := mul_le_mul_of_nonneg_left hlogbound (show 0 ≤ Cvar * (B / L) by positivity)
    calc
      _ ≤ Cvar * (B / L) * (Z * F) := hh
      _ = _ := by ring
  have hrec : 1 / (T : ℝ) ≤ 1 / L := one_div_le_one_div_of_le hL0 hLT
  have htail : Ctail / (T : ℝ) ≤ Ctail * (F / L) := by
    have h1 := mul_le_mul_of_nonneg_left hrec hCtail
    have h2 : Ctail * (1 / L) ≤ Ctail * (F / L) := by
      apply mul_le_mul_of_nonneg_left _ hCtail
      apply div_le_div_of_nonneg_right _ hL0.le
      exact hF
    calc
      _ = Ctail * (1 / (T : ℝ)) := by ring
      _ ≤ Ctail * (1 / L) := h1
      _ ≤ _ := h2
  have hinner : Cvar * (B / L) * (Real.log (T : ℝ) + Cprime) + Ctail / (T : ℝ) ≤
      (Cvar * B * Z + Ctail) * (F / L) := by nlinarith
  have hcoef : Q * (Cvar * B * Z + Ctail) ≤ D * (B + 1) := by
    have hZC : 0 ≤ Cvar * Z := mul_nonneg hCvar hZ
    have hcoef' : Cvar * B * Z + Ctail ≤ (Cvar * Z + Ctail + 1) * (B + 1) := by
      nlinarith [mul_nonneg hCtail hB]
    have hh := mul_le_mul_of_nonneg_left hcoef' hQ
    dsimp [D]
    nlinarith
  have hbase : 0 ≤ F ^ (2 * m + 1) / L := div_nonneg (pow_nonneg hF0 _) hL0.le
  calc
    _ ≤ (Q * F ^ (2 * m)) * ((Cvar * B * Z + Ctail) * (F / L)) :=
      mul_le_mul hscaleB hinner hinner0 (by positivity)
    _ = (Q * (Cvar * B * Z + Ctail)) * (F ^ (2 * m + 1) / L) := by
      rw [pow_add, pow_one]
      ring
    _ ≤ (D * (B + 1)) * (F ^ (2 * m + 1) / L) :=
      mul_le_mul_of_nonneg_right hcoef hbase
    _ = _ := rfl

/-- Quantitative variation of the normalized mass Euler product on a
logarithmic window. -/
theorem mass_product_variation_log (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 < D ∧ ∃ q : ℕ, ∀ (B L : ℝ), 0 ≤ B → 1 ≤ L →
      ∀ (H : ℕ) (S : Finset ℕ), (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H →
      ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re → ‖s‖ + ‖t‖ ≤ B / L →
        ‖(∏' p : ℕ, GPY.MassEulerAnalytic.factor S p (s, t)) -
            (singularSeries S : ℂ)‖ ≤
          D * (B + 1) * ((1 + Real.log L) ^ q / L) := by
  obtain ⟨Cprod, hCprod, m, Cvar, hCvar, Cprime, hCprime, Ctail, hCtail, hvar⟩ :=
    mass_product_variation k
  obtain ⟨D, hD, hmajor⟩ := variation_majorant_log_bound A Cprod Cvar Cprime Ctail m
    hA hCprod.le hCvar hCprime.le hCtail
  refine ⟨D, hD, 2 * m + 1, ?_⟩
  intro B L hB hL H S hH hk hs s t hs0 ht0 hst
  obtain ⟨hT2, hLT, hAT, hTupper⟩ := cutoff_properties A L hA hL
  have hHT : H ≤ cutoff A L := by exact_mod_cast hH.trans hAT
  have hvar' := hvar H S hk hs (cutoff A L) hT2 hHT s t hs0 ht0
  have hlog : 0 ≤ Real.log (cutoff A L : ℝ) + Cprime := by
    linarith [Real.log_natCast_nonneg (cutoff A L)]
  have hinner := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst hCvar) hlog
  have houter := mul_le_mul_of_nonneg_left (add_le_add_right hinner (Ctail / (cutoff A L : ℝ)))
    (sq_nonneg (Cprod * logScale H ^ m))
  exact (hvar'.trans (by simpa only [add_comm] using houter)).trans (hmajor B L hB hL H hH)

/-- Quantitative variation of the normalized prime-conditioned product on a
logarithmic window, uniformly for inside and outside shifts. -/
theorem prime_product_variation_log (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 < D ∧ ∃ q : ℕ, ∀ (B L : ℝ), 0 ≤ B → 1 ≤ L →
      ∀ (H : ℕ) (S : Finset ℕ) (h : ℕ),
        (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H → h ≤ H →
      ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re → ‖s‖ + ‖t‖ ≤ B / L →
        ‖(∏' p : ℕ, GPY.PrimeEulerAnalytic.factor S h p (s, t)) -
            (singularSeries (insert h S) : ℂ)‖ ≤
          D * (B + 1) * ((1 + Real.log L) ^ q / L) := by
  obtain ⟨Cprod, hCprod, m, Cvar, hCvar, Cprime, hCprime, Ctail, hCtail, hvar⟩ :=
    prime_product_variation k
  obtain ⟨D, hD, hmajor⟩ := variation_majorant_log_bound A Cprod Cvar Cprime Ctail m
    hA hCprod.le hCvar hCprime.le hCtail
  refine ⟨D, hD, 2 * m + 1, ?_⟩
  intro B L hB hL H S h hH hk hs hh s t hs0 ht0 hst
  obtain ⟨hT2, hLT, hAT, hTupper⟩ := cutoff_properties A L hA hL
  have hHT : H ≤ cutoff A L := by exact_mod_cast hH.trans hAT
  have hvar' := hvar H S h hk hs hh (cutoff A L) hT2 hHT s t hs0 ht0
  have hlog : 0 ≤ Real.log (cutoff A L : ℝ) + Cprime := by
    linarith [Real.log_natCast_nonneg (cutoff A L)]
  have hinner := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst hCvar) hlog
  have houter := mul_le_mul_of_nonneg_left (add_le_add_right hinner (Ctail / (cutoff A L : ℝ)))
    (sq_nonneg (Cprod * logScale H ^ m))
  exact (hvar'.trans (by simpa only [add_comm] using houter)).trans (hmajor B L hB hL H hH)

#print axioms variation_majorant_log_bound
#print axioms mass_product_variation_log
#print axioms prime_product_variation_log
end GPY.GrowingEuler
