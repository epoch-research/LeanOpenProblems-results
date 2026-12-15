import Submission.GPY.LogWindowBounds
import Submission.GPY.ScaledEulerPointwise

/-!
# Uniform near-origin convergence for logarithmic GPY windows

For each fixed tuple size, the normalized mass and prime-conditioned Euler
products approach their singular series uniformly for all tuples in windows
`H ≤ A L` and all right-half-plane frequencies of size `O(1/L)`.  This is
an unconditional result.  It controls compact scaled-frequency boxes, but
does not by itself justify discarding the tails of the double Mellin
integrals or prove the truncated divisor-sum asymptotics.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.UniformNearOrigin
open GPY.ScaleBounds GPY.LogWindowBounds GPY.UniformEulerVariation
open GPY.SingularConvergence GPY.ScaledEulerPointwise GPY.EulerAbsolute

/-- The explicit variation majorant vanishes uniformly for logarithmic
windows and frequencies bounded by `B/L`. -/
theorem eventually_variation_majorant_small
    (A B Cprod Cvar Cprime Ctail : ℝ) (m : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hCprod : 0 ≤ Cprod) (hCvar : 0 ≤ Cvar)
    (hCprime : 0 ≤ Cprime) (hCtail : 0 ≤ Ctail) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ H : ℕ, (H : ℝ) ≤ A * L →
      (Cprod * logScale H ^ m) ^ 2 *
        (Cvar * (B / L) * (Real.log (cutoff A L : ℝ) + Cprime) +
          Ctail / (cutoff A L : ℝ)) ≤ ε := by
  let D : ℝ := 1 + Real.log (A + 4)
  let Z : ℝ := D + Cprime
  let K : ℝ := (Cprod * D ^ m) ^ 2 * (Cvar * B * Z + Ctail)
  have hD : 1 ≤ D := by
    dsimp [D]
    have h := Real.log_nonneg (show 1 ≤ A + 4 by linarith)
    linarith
  have hZ : 0 ≤ Z := by dsimp [Z]; linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlim : Tendsto (fun L : ℝ => K * ((1 + Real.log L) ^ (2 * m + 1) / L))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_log_one_add_pow_div (2 * m + 1)).const_mul K
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually_lt_const hε] with L hL hsmall H hH
  let F : ℝ := 1 + Real.log L
  let T : ℕ := cutoff A L
  have hL0 : 0 < L := by linarith
  have hF : 1 ≤ F := by dsimp [F]; linarith [Real.log_nonneg hL]
  have hF0 : 0 ≤ F := by linarith
  obtain ⟨hT2, hLT, hAT, hTupper⟩ := cutoff_properties A L hA hL
  have hT0 : (0 : ℝ) < T := by dsimp [T]; exact_mod_cast (show 0 < cutoff A L by omega)
  obtain ⟨hwindow, hlogT⟩ := log_window_le A L hA hL H hH
  have hscale : logScale H ≤ D * F := by simpa only [D, F] using hwindow
  have hscale0 : 0 ≤ logScale H := le_trans (by norm_num) (logScale_ge_one H)
  have hscaleB : (Cprod * logScale H ^ m) ^ 2 ≤
      (Cprod * D ^ m) ^ 2 * F ^ (2 * m) := by
    have hp := pow_le_pow_left₀ hscale0 hscale m
    have hc := mul_le_mul_of_nonneg_left hp hCprod
    have hc0 : 0 ≤ Cprod * logScale H ^ m := mul_nonneg hCprod (pow_nonneg hscale0 _)
    have hsquare := pow_le_pow_left₀ hc0 hc 2
    calc
      _ ≤ (Cprod * (D * F) ^ m) ^ 2 := hsquare
      _ = (Cprod * D ^ m) ^ 2 * F ^ (2 * m) := by
        simp only [mul_pow, ← pow_mul, Nat.mul_comm 2 m]
        ring
  have hlogbound : Real.log (T : ℝ) + Cprime ≤ Z * F := by
    dsimp [T, Z, D, F] at *
    nlinarith [mul_nonneg (Real.log_nonneg (show 1 ≤ A + 4 by linarith))
      (Real.log_nonneg hL)]
  have hlog0 : 0 ≤ Real.log (T : ℝ) + Cprime := by
    have h := Real.log_natCast_nonneg T
    linarith
  have hinner0 : 0 ≤ Cvar * (B / L) * (Real.log (T : ℝ) + Cprime) + Ctail / (T : ℝ) := by
    positivity
  have hfirst : Cvar * (B / L) * (Real.log (T : ℝ) + Cprime) ≤
      (Cvar * B * Z) * (F / L) := by
    have hm := mul_le_mul_of_nonneg_left hlogbound (show 0 ≤ Cvar * (B / L) by positivity)
    calc
      _ ≤ Cvar * (B / L) * (Z * F) := hm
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
  have hbound : (Cprod * logScale H ^ m) ^ 2 *
      (Cvar * (B / L) * (Real.log (T : ℝ) + Cprime) + Ctail / (T : ℝ)) ≤
      K * ((1 + Real.log L) ^ (2 * m + 1) / L) := by
    calc
      _ ≤ ((Cprod * D ^ m) ^ 2 * F ^ (2 * m)) *
          ((Cvar * B * Z + Ctail) * (F / L)) :=
        mul_le_mul hscaleB hinner hinner0 (by positivity)
      _ = _ := by
        dsimp [K, F]
        rw [pow_add, pow_one]
        ring
  exact hbound.trans hsmall.le

/-- Uniform near-origin convergence of normalized mass products for all
`k`-tuples in logarithmic windows. -/
theorem mass_uniform_near_origin (k : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H →
      ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re → ‖s‖ + ‖t‖ ≤ B / L →
        ‖(∏' p : ℕ, GPY.MassEulerAnalytic.factor S p (s, t)) -
          (singularSeries S : ℂ)‖ ≤ ε := by
  obtain ⟨Cprod, hCprod, m, Cvar, hCvar, Cprime, hCprime, Ctail, hCtail, hvar⟩ :=
    mass_product_variation k
  have hevent := eventually_variation_majorant_small A B Cprod Cvar Cprime Ctail m
    hA hB hCprod.le hCvar hCprime.le hCtail ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), hevent] with L hL hsmall H S hH hk hsup s t hs ht hst
  obtain ⟨hT2, hLT, hAT, hTupper⟩ := cutoff_properties A L hA hL
  have hHT : H ≤ cutoff A L := by exact_mod_cast hH.trans hAT
  have hvar' := hvar H S hk hsup (cutoff A L) hT2 hHT s t hs ht
  have hlog : 0 ≤ Real.log (cutoff A L : ℝ) + Cprime := by
    linarith [Real.log_natCast_nonneg (cutoff A L)]
  have hinner := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst hCvar) hlog
  have houter := mul_le_mul_of_nonneg_left (add_le_add_right hinner (Ctail / (cutoff A L : ℝ)))
    (sq_nonneg (Cprod * logScale H ^ m))
  exact (hvar'.trans (by simpa only [add_comm] using houter)).trans (hsmall H hH)

/-- The same uniform limit for prime-conditioned products and every
inside or outside distinguished shift. -/
theorem prime_uniform_near_origin (k : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ) (h : ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H → h ≤ H →
      ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re → ‖s‖ + ‖t‖ ≤ B / L →
        ‖(∏' p : ℕ, GPY.PrimeEulerAnalytic.factor S h p (s, t)) -
          (singularSeries (insert h S) : ℂ)‖ ≤ ε := by
  obtain ⟨Cprod, hCprod, m, Cvar, hCvar, Cprime, hCprime, Ctail, hCtail, hvar⟩ :=
    prime_product_variation k
  have hevent := eventually_variation_majorant_small A B Cprod Cvar Cprime Ctail m
    hA hB hCprod.le hCvar hCprime.le hCtail ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), hevent] with L hL hsmall H S h hH hk hsup hh s t hs ht hst
  obtain ⟨hT2, hLT, hAT, hTupper⟩ := cutoff_properties A L hA hL
  have hHT : H ≤ cutoff A L := by exact_mod_cast hH.trans hAT
  have hvar' := hvar H S h hk hsup hh (cutoff A L) hT2 hHT s t hs ht
  have hlog : 0 ≤ Real.log (cutoff A L : ℝ) + Cprime := by
    linarith [Real.log_natCast_nonneg (cutoff A L)]
  have hinner := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst hCvar) hlog
  have houter := mul_le_mul_of_nonneg_left (add_le_add_right hinner (Ctail / (cutoff A L : ℝ)))
    (sq_nonneg (Cprod * logScale H ^ m))
  exact (hvar'.trans (by simpa only [add_comm] using houter)).trans (hsmall H hH)

#print axioms eventually_variation_majorant_small
#print axioms mass_uniform_near_origin
#print axioms prime_uniform_near_origin
end GPY.UniformNearOrigin
