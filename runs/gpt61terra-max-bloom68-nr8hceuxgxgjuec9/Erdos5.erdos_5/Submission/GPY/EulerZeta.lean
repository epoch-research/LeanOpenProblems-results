import Submission.GPY.EulerLimit
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Zeta factorization of the infinite GPY Euler products

On fixed positive vertical lines the raw products from `EulerLimit` are
exactly the product of the normalized analytic Euler factor and the
appropriate ratio of Riemann zeta functions.  This is a rigorous
positive-half-plane identity, with no contour shift or growing-tuple
uniformity claim.
-/

open Complex Filter Set MeasureTheory Real Finset
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.EulerZeta
open GPY.EulerAbsolute GPY.EulerLimit GPY.RootDensity GPY.SelbergBridge
open GPY.LocalEuler GPY.LocalAnalytic

/-- The finite reciprocal-zeta Euler product through a primorial cutoff. -/
noncomputable def zetaCutoff (M : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ (primorial M).primeFactors, (1 - GPY.MassEulerAnalytic.kernel p s)

/-- The finite reciprocal-zeta product converges to the reciprocal of zeta
whenever `Re(s)>0`. -/
theorem tendsto_zetaCutoff (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun M : ℕ => zetaCutoff M s) atTop (𝓝 (riemannZeta (1 + s))⁻¹) := by
  have hs' : 1 < (1 + s).re := by simp; linarith
  have hz : riemannZeta (1 + s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs'
  have h := (riemannZeta_eulerProduct hs').inv₀ hz
  have h' := h.comp (Filter.tendsto_add_atTop_nat 1)
  have heq : (fun M : ℕ => (∏ p ∈ (M + 1).primesBelow,
      (1 - (p : ℂ) ^ (-(1 + s)))⁻¹)⁻¹) = fun M => zetaCutoff M s := by
    funext M
    rw [← Finset.prod_inv_distrib]
    simp only [inv_inv, Nat.primesBelow_eq_filter_range, ← Nat.primesLE_eq_filter_range,
      ← primeFactors_primorial]
    rfl
  simp only [Function.comp_def] at h'
  rw [heq] at h'
  exact h'

/-- Positive equal-real-part lines lie in the product-convergence region. -/
theorem line_pair_mem_region (c t u : ℝ) (hc : 0 < c) :
    (line c t, line c u) ∈ GPY.MassEulerAnalytic.region := by
  simp only [GPY.MassEulerAnalytic.region, Set.mem_ofPred_eq, line_re, Complex.add_re]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- A generic finite normalized Euler-factor identity passes to the limit
and becomes a zeta ratio.  No nonvanishing of normalized factors is needed. -/
theorem rawProduct_eq_normalized_mul_zeta (ν : ArithmeticFunction ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ))
    (k : ℕ) (t u : ℝ) (G : ℕ → ℂ) (g : ℂ)
    (hG : HasProd G g) (hGnonprime : ∀ p, ¬ p.Prime → G p = 1)
    (hlocal : ∀ p, p.Prime →
      rawFactor ν p (line c t) (line c u) *
          (1 - GPY.MassEulerAnalytic.kernel p (line c t + line c u)) ^ k =
        G p * ((1 - GPY.MassEulerAnalytic.kernel p (line c t)) ^ k *
          (1 - GPY.MassEulerAnalytic.kernel p (line c u)) ^ k)) :
    rawProduct ν c t u = g *
      (riemannZeta (1 + line c t + line c u) ^ k /
        (riemannZeta (1 + line c t) ^ k * riemannZeta (1 + line c u) ^ k)) := by
  let s := line c t
  let v := line c u
  have hs : 0 < s.re := by simpa [s] using hc
  have hv : 0 < v.re := by simpa [v] using hc
  have hsv : 0 < (s + v).re := by simp [s, v]; linarith
  have hzs : riemannZeta (1 + s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  have hzv : riemannZeta (1 + v) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  have hzsv : riemannZeta (1 + (s + v)) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  have hgM : Tendsto (fun M : ℕ => ∏ p ∈ (primorial M).primeFactors, G p) atTop (𝓝 g) := by
    have h := hG.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have heq (M : ℕ) : (∏ p ∈ Finset.range (M + 1), G p) =
        ∏ p ∈ (primorial M).primeFactors, G p := by
      classical
      rw [primeFactors_primorial, Nat.primesLE_eq_filter_range, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p hp
      by_cases hp' : p.Prime
      · simp [hp']
      · simp [hp', hGnonprime p hp']
    simpa only [Function.comp_def, heq] using h
  have hfinite (M : ℕ) :
      rawCutoff ν c M t u * zetaCutoff M (s + v) ^ k =
        (∏ p ∈ (primorial M).primeFactors, G p) *
          (zetaCutoff M s ^ k * zetaCutoff M v ^ k) := by
    have hraw : rawCutoff ν c M t u =
        ∏ p ∈ (primorial M).primeFactors, rawFactor ν p s v := by
      unfold rawCutoff
      apply Finset.prod_congr rfl
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      simp [rawFactor, hp', s, v]
    rw [hraw, zetaCutoff, zetaCutoff, zetaCutoff,
      ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    exact hlocal p (Nat.prime_of_mem_primeFactors hp)
  have hl := (tendsto_rawCutoff ν C c hC hc hν t u).mul ((tendsto_zetaCutoff (s + v) hsv).pow k)
  have hr := hgM.mul (((tendsto_zetaCutoff s hs).pow k).mul ((tendsto_zetaCutoff v hv).pow k))
  have he : rawProduct ν c t u * ((riemannZeta (1 + (s + v)))⁻¹) ^ k =
      g * (((riemannZeta (1 + s))⁻¹) ^ k * ((riemannZeta (1 + v))⁻¹) ^ k) := by
    apply tendsto_nhds_unique hl
    apply hr.congr'
    filter_upwards [] with M
    exact (hfinite M).symm
  have hzsp : riemannZeta (1 + s) ^ k ≠ 0 := pow_ne_zero _ hzs
  have hzvp : riemannZeta (1 + v) ^ k ≠ 0 := pow_ne_zero _ hzv
  have hzsvp : riemannZeta (1 + (s + v)) ^ k ≠ 0 := pow_ne_zero _ hzsv
  simp only [inv_pow] at he
  change rawProduct ν c t u = g *
    (riemannZeta (1 + s + v) ^ k / (riemannZeta (1 + s) ^ k * riemannZeta (1 + v) ^ k))
  rw [show 1 + s + v = 1 + (s + v) by ring]
  field_simp at he ⊢
  linear_combination he

/-- The raw mass Euler product is its normalized analytic product times the
GPY zeta ratio. -/
theorem mass_rawProduct_eq_zeta (S : Finset ℕ) (c t u : ℝ) (hc : 0 < c) :
    rawProduct (massDensity S) c t u =
      (∏' p : ℕ, GPY.MassEulerAnalytic.factor S p (line c t, line c u)) *
        (riemannZeta (1 + line c t + line c u) ^ S.card /
          (riemannZeta (1 + line c t) ^ S.card * riemannZeta (1 + line c u) ^ S.card)) := by
  let z := (line c t, line c u)
  have hz : z ∈ GPY.MassEulerAnalytic.region := line_pair_mem_region c t u hc
  apply rawProduct_eq_normalized_mul_zeta (massDensity S) (S.card : ℝ) c
    (Nat.cast_nonneg _) hc (fun p hp => massDensity_prime_norm_le S hp)
    S.card t u (fun p => GPY.MassEulerAnalytic.factor S p z)
    (∏' p : ℕ, GPY.MassEulerAnalytic.factor S p z)
  · exact (GPY.MassEulerAnalytic.hasProdLocallyUniformlyOn_factor S).hasProd hz
  · intro p hp
    simp [GPY.MassEulerAnalytic.factor, hp]
  · intro p hp
    have hden : denominator S.card (GPY.MassEulerAnalytic.kernel p (line c t))
        (GPY.MassEulerAnalytic.kernel p (line c u)) ≠ 0 :=
      GPY.MassEulerAnalytic.denominator_ne_zero_of_region S.card hp.two_le hz
    rw [GPY.MassEulerAnalytic.factor_eq_normalized_euler S hp]
    simp only [rawFactor, if_pos hp]
    exact (div_mul_cancel₀ _ hden).symm

/-- The raw prime-conditioned product has the same zeta ratio with its
effective degree, for either an inside or outside distinguished shift. -/
theorem prime_rawProduct_eq_zeta (S : Finset ℕ) (h : ℕ) (c t u : ℝ) (hc : 0 < c) :
    rawProduct (primeDensity S h) c t u =
      (∏' p : ℕ, GPY.PrimeEulerAnalytic.factor S h p (line c t, line c u)) *
        (riemannZeta (1 + line c t + line c u) ^ GPY.PrimeEulerAnalytic.degree S h /
          (riemannZeta (1 + line c t) ^ GPY.PrimeEulerAnalytic.degree S h *
            riemannZeta (1 + line c u) ^ GPY.PrimeEulerAnalytic.degree S h)) := by
  let z := (line c t, line c u)
  let k := GPY.PrimeEulerAnalytic.degree S h
  have hz : z ∈ GPY.MassEulerAnalytic.region := line_pair_mem_region c t u hc
  apply rawProduct_eq_normalized_mul_zeta (primeDensity S h) (2 * (S.card : ℝ)) c
    (by positivity) hc (fun p hp => primeDensity_prime_norm_le S h hp)
    k t u (fun p => GPY.PrimeEulerAnalytic.factor S h p z)
    (∏' p : ℕ, GPY.PrimeEulerAnalytic.factor S h p z)
  · exact (GPY.PrimeEulerAnalytic.hasProdLocallyUniformlyOn_factor S h).hasProd hz
  · intro p hp
    simp [GPY.PrimeEulerAnalytic.factor, hp]
  · intro p hp
    have hden : denominator k (GPY.MassEulerAnalytic.kernel p (line c t))
        (GPY.MassEulerAnalytic.kernel p (line c u)) ≠ 0 :=
      GPY.MassEulerAnalytic.denominator_ne_zero_of_region k hp.two_le hz
    rw [GPY.PrimeEulerAnalytic.factor_eq_normalized_euler S h hp]
    simp only [rawFactor, if_pos hp]
    exact (div_mul_cancel₀ _ hden).symm

/-- The actual mass local term is exactly a double Mellin integral of the
normalized analytic product and the zeta ratio. -/
theorem mass_eq_zeta_euler_integral (R ell : ℕ) (S : Finset ℕ)
    (hR : 0 < R) (hdeg : 0 < S.card + ell) (c : ℝ) (hc : 0 < c) :
    (GPY.Unweighted.unweightedMain 1 R S (GPY.DivisorExpansion.gpyCoefficient R ell S) : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ t : ℝ, ∫ u : ℝ,
          GPY.VerticalKernel.kernel (S.card + ell) c ((1 : ℝ) / (R : ℝ)) t *
          GPY.VerticalKernel.kernel (S.card + ell) c ((1 : ℝ) / (R : ℝ)) u *
          ((∏' p : ℕ, GPY.MassEulerAnalytic.factor S p (line c t, line c u)) *
            (riemannZeta (1 + line c t + line c u) ^ S.card /
              (riemannZeta (1 + line c t) ^ S.card * riemannZeta (1 + line c u) ^ S.card))) := by
  rw [mass_eq_infinite_euler_integral R ell S hR hdeg c hc]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with t
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with u
  rw [infiniteIntegrand, mass_rawProduct_eq_zeta S c t u hc]

/-- The corresponding exact prime-conditioned local integral, with the
effective degree applying to both inside and outside shifts. -/
theorem prime_eq_zeta_euler_integral (R ell h : ℕ) (S : Finset ℕ)
    (hR : 0 < R) (hdeg : 0 < S.card + ell) (c : ℝ) (hc : 0 < c) :
    (GPY.BVQuantitative.primeLocalMain 1 R ell h S : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ t : ℝ, ∫ u : ℝ,
          GPY.VerticalKernel.kernel (S.card + ell) c ((1 : ℝ) / (R : ℝ)) t *
          GPY.VerticalKernel.kernel (S.card + ell) c ((1 : ℝ) / (R : ℝ)) u *
          ((∏' p : ℕ, GPY.PrimeEulerAnalytic.factor S h p (line c t, line c u)) *
            (riemannZeta (1 + line c t + line c u) ^ GPY.PrimeEulerAnalytic.degree S h /
              (riemannZeta (1 + line c t) ^ GPY.PrimeEulerAnalytic.degree S h *
                riemannZeta (1 + line c u) ^ GPY.PrimeEulerAnalytic.degree S h))) := by
  rw [prime_eq_infinite_euler_integral R ell h S hR hdeg c hc]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with t
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with u
  rw [infiniteIntegrand, prime_rawProduct_eq_zeta S h c t u hc]

#print axioms tendsto_zetaCutoff
#print axioms rawProduct_eq_normalized_mul_zeta
#print axioms mass_rawProduct_eq_zeta
#print axioms prime_rawProduct_eq_zeta
#print axioms mass_eq_zeta_euler_integral
#print axioms prime_eq_zeta_euler_integral
end GPY.EulerZeta
