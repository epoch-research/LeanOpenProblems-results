import Submission.GPY.EulerGrowthWindow

/-!
# Uniform scaled Euler-product limits on compact frequency boxes

For logarithmic tuple windows, both normalized GPY Euler products multiplied
by the scaled zeta ratio converge uniformly on every bounded scaled-frequency
box to the singular series times the rational GPY pole kernel.  This is an
unconditional compact-box result.  It does not yet control the unbounded
frequency tails in the double Mellin integrals.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.UniformScaledEuler
open GPY.ScaleBounds GPY.LogWindowBounds GPY.UniformNearOrigin GPY.ScaledEulerPointwise
open GPY.ScaledZetaUniform GPY.EulerGrowthWindow GPY.SingularConvergence
open GPY.UniformEulerFactors

/-- A useful two-factor difference inequality, valid even when factors
vanish. -/
theorem norm_mul_sub_mul_le (P S Z M : ℂ) :
    ‖P * Z - S * M‖ ≤ ‖P‖ * ‖Z - M‖ + ‖P - S‖ * ‖M‖ := by
  have heq : P * Z - S * M = P * (Z - M) + (P - S) * M := by ring
  rw [heq]
  calc
    _ ≤ ‖P * (Z - M)‖ + ‖(P - S) * M‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul, norm_mul]

/-- Uniform convergence of the factorized mass kernel on bounded
scaled-frequency boxes. -/
theorem mass_factorized_uniform (k : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H →
      ∀ (s t : ℂ), 1 ≤ s.re → 1 ≤ t.re → ‖s‖ + ‖t‖ ≤ B →
        ‖(∏' p : ℕ, GPY.MassEulerAnalytic.factor S p (scaled s L, scaled t L)) *
            scaledZetaRatio k s t L -
          (singularSeries S : ℂ) * (s * t / (s + t)) ^ k‖ ≤ ε := by
  obtain ⟨C, hC, hzeta⟩ := scaled_zeta_ratio_uniform k B hB
  let M : ℝ := (1 + B ^ 2) ^ k
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let e1 : ℝ := ε / (2 * (C + 1))
  let e2 : ℝ := ε / (2 * (M + 1))
  have he1 : 0 < e1 := by dsimp [e1]; positivity
  have he2 : 0 < e2 := by dsimp [e2]; positivity
  have hCe1 : C * e1 ≤ ε / 2 := by
    dsimp [e1]
    have hd : 0 < 2 * (C + 1) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith
  have hMe2 : M * e2 ≤ ε / 2 := by
    dsimp [e2]
    have hd : 0 < 2 * (M + 1) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), hzeta,
    mass_product_div_scale_uniform k A hA e1 he1,
    mass_uniform_near_origin k A B hA hB e2 he2] with L hL hz hg hn H S hH hk hsup s t hs ht hst
  have hL0 : 0 < L := by linarith
  have hs0 : 0 ≤ (scaled s L).re := (scaled_re_pos (by linarith) hL0).le
  have ht0 : 0 ≤ (scaled t L).re := (scaled_re_pos (by linarith) hL0).le
  have hscaled : ‖scaled s L‖ + ‖scaled t L‖ ≤ B / L := by
    rw [norm_scaled s hL0, norm_scaled t hL0, ← add_div]
    exact div_le_div_of_nonneg_right hst hL0.le
  let P : ℂ := ∏' p : ℕ, GPY.MassEulerAnalytic.factor S p (scaled s L, scaled t L)
  let Z : ℂ := scaledZetaRatio k s t L
  let Q : ℂ := (s * t / (s + t)) ^ k
  have hp := hg H S hH hk hsup (scaled s L) (scaled t L) hs0 ht0
  have hnear := hn H S hH hk hsup (scaled s L) (scaled t L) hs0 ht0 hscaled
  have hzeta' := hz k (le_refl k) s t hs ht hst
  have hQ : ‖Q‖ ≤ M := norm_pole_kernel_pow_le k k (le_refl k) B hB s t hs ht hst
  have hfirst : ‖P‖ * ‖Z - Q‖ ≤ C * e1 := by
    have h := mul_le_mul_of_nonneg_left hzeta' (norm_nonneg P)
    have h' := mul_le_mul_of_nonneg_left hp hC
    calc
      _ ≤ ‖P‖ * (C / L) := h
      _ = C * (‖P‖ / L) := by ring
      _ ≤ C * e1 := h'
  have hsecond : ‖P - (singularSeries S : ℂ)‖ * ‖Q‖ ≤ M * e2 := by
    have h := mul_le_mul hnear hQ (norm_nonneg Q) he2.le
    nlinarith
  exact (norm_mul_sub_mul_le P (singularSeries S : ℂ) Z Q).trans
    ((add_le_add hfirst hsecond).trans (by linarith))

/-- The same uniform compact-box limit for prime-conditioned products,
including inside and outside shifts. -/
theorem prime_factorized_uniform (k : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ) (h : ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H → h ≤ H →
      ∀ (s t : ℂ), 1 ≤ s.re → 1 ≤ t.re → ‖s‖ + ‖t‖ ≤ B →
        ‖(∏' p : ℕ, GPY.PrimeEulerAnalytic.factor S h p (scaled s L, scaled t L)) *
            scaledZetaRatio (GPY.PrimeEulerAnalytic.degree S h) s t L -
          (singularSeries (insert h S) : ℂ) *
            (s * t / (s + t)) ^ GPY.PrimeEulerAnalytic.degree S h‖ ≤ ε := by
  obtain ⟨C, hC, hzeta⟩ := scaled_zeta_ratio_uniform k B hB
  let M : ℝ := (1 + B ^ 2) ^ k
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let e1 : ℝ := ε / (2 * (C + 1))
  let e2 : ℝ := ε / (2 * (M + 1))
  have he1 : 0 < e1 := by dsimp [e1]; positivity
  have he2 : 0 < e2 := by dsimp [e2]; positivity
  have hCe1 : C * e1 ≤ ε / 2 := by
    dsimp [e1]
    have hd : 0 < 2 * (C + 1) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith
  have hMe2 : M * e2 ≤ ε / 2 := by
    dsimp [e2]
    have hd : 0 < 2 * (M + 1) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), hzeta,
    prime_product_div_scale_uniform k A hA e1 he1,
    prime_uniform_near_origin k A B hA hB e2 he2] with L hL hz hg hn H S h hH hk hsup hh s t hs ht hst
  have hL0 : 0 < L := by linarith
  have hs0 : 0 ≤ (scaled s L).re := (scaled_re_pos (by linarith) hL0).le
  have ht0 : 0 ≤ (scaled t L).re := (scaled_re_pos (by linarith) hL0).le
  have hscaled : ‖scaled s L‖ + ‖scaled t L‖ ≤ B / L := by
    rw [norm_scaled s hL0, norm_scaled t hL0, ← add_div]
    exact div_le_div_of_nonneg_right hst hL0.le
  let d := GPY.PrimeEulerAnalytic.degree S h
  have hd : d ≤ k := by simpa only [d, hk] using prime_degree_le_card S h
  let P : ℂ := ∏' p : ℕ, GPY.PrimeEulerAnalytic.factor S h p (scaled s L, scaled t L)
  let Z : ℂ := scaledZetaRatio d s t L
  let Q : ℂ := (s * t / (s + t)) ^ d
  have hp := hg H S h hH hk hsup hh (scaled s L) (scaled t L) hs0 ht0
  have hnear := hn H S h hH hk hsup hh (scaled s L) (scaled t L) hs0 ht0 hscaled
  have hzeta' := hz d hd s t hs ht hst
  have hQ : ‖Q‖ ≤ M := norm_pole_kernel_pow_le k d hd B hB s t hs ht hst
  have hfirst : ‖P‖ * ‖Z - Q‖ ≤ C * e1 := by
    have h' := mul_le_mul_of_nonneg_left hp hC
    calc
      _ ≤ ‖P‖ * (C / L) := mul_le_mul_of_nonneg_left hzeta' (norm_nonneg P)
      _ = C * (‖P‖ / L) := by ring
      _ ≤ C * e1 := h'
  have hsecond : ‖P - (singularSeries (insert h S) : ℂ)‖ * ‖Q‖ ≤ M * e2 := by
    have h' := mul_le_mul hnear hQ (norm_nonneg Q) he2.le
    nlinarith
  exact (norm_mul_sub_mul_le P (singularSeries (insert h S) : ℂ) Z Q).trans
    ((add_le_add hfirst hsecond).trans (by linarith))

#print axioms norm_mul_sub_mul_le
#print axioms mass_factorized_uniform
#print axioms prime_factorized_uniform
end GPY.UniformScaledEuler
