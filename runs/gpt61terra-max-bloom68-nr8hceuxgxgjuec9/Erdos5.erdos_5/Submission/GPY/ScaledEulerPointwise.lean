import Submission.GPY.EulerZeta
import Submission.GPY.MassEulerHolomorphic
import Submission.GPY.PrimeEulerHolomorphic
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Pointwise scaling of the GPY Euler product near the zeta pole

At fixed imaginary frequencies and for a fixed tuple, the normalized raw
Euler product has the expected rational pointwise scaling limit as the
vertical line approaches the zeta pole.  This uses only the local residue of
zeta and continuity of the fixed-tuple normalized product.  It does not
justify taking this limit under the double integral, nor does it provide
uniformity for growing tuples.
-/

open Complex Filter Set MeasureTheory Real Finset
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.ScaledEulerPointwise
open GPY.EulerAbsolute GPY.EulerLimit GPY.EulerZeta GPY.RootDensity
open GPY.SingularConvergence

/-- Shrink a complex frequency by a positive real scale. -/
noncomputable def scaled (z : ℂ) (L : ℝ) : ℂ := z / (L : ℂ)

/-- The entire function obtained by removing zeta's pole at one. -/
noncomputable def poleRemoved (z : ℂ) : ℂ := riemannZeta₁ (1 + z)

@[simp] theorem poleRemoved_zero : poleRemoved 0 = 1 := by simp [poleRemoved]

theorem poleRemoved_continuous : Continuous poleRemoved := by
  unfold poleRemoved
  exact differentiable_riemannZeta₁.continuous.comp (by fun_prop)

/-- Every fixed complex frequency, divided by a real scale going to
infinity, tends to zero. -/
theorem tendsto_scaled_zero (z : ℂ) : Tendsto (fun L : ℝ => scaled z L) atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℝ => ((L⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  simpa [scaled, div_eq_mul_inv, ← Complex.ofReal_inv] using h.const_mul z

theorem tendsto_poleRemoved_scaled (z : ℂ) :
    Tendsto (fun L : ℝ => poleRemoved (scaled z L)) atTop (𝓝 1) := by
  simpa only [poleRemoved_zero, Function.comp_def] using
    (poleRemoved_continuous.tendsto 0).comp (tendsto_scaled_zero z)

/-- Positive real part is preserved by positive real scaling. -/
theorem scaled_re_pos {z : ℂ} (hz : 0 < z.re) {L : ℝ} (hL : 0 < L) :
    0 < (scaled z L).re := by
  simp only [scaled, Complex.div_ofReal_re]
  exact div_pos hz hL

/-- In the positive half-plane, removing the pole gives a nonzero value. -/
theorem poleRemoved_ne_zero {z : ℂ} (hz : 0 < z.re) : poleRemoved z ≠ 0 := by
  have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos hz
  have h1 : (1 : ℂ) + z ≠ 1 := by
    intro h
    exact hz0 (add_eq_left.mp h)
  have hζ : riemannZeta (1 + z) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  have heq := riemannZeta_eq_inv_sub_mul h1
  simp only [add_sub_cancel_left] at heq
  unfold poleRemoved
  intro hzero
  rw [hzero, mul_zero] at heq
  exact hζ heq

/-- The scaled zeta ratio appearing in the GPY Mellin integral. -/
noncomputable def scaledZetaRatio (k : ℕ) (s t : ℂ) (L : ℝ) : ℂ :=
  (L : ℂ) ^ k * (riemannZeta (1 + scaled (s + t) L) ^ k /
    (riemannZeta (1 + scaled s L) ^ k * riemannZeta (1 + scaled t L) ^ k))

/-- Removing the pole gives an exact algebraic separation into the model
rational kernel and a quotient of entire, nonzero pole-removed factors. -/
theorem scaledZetaRatio_eq (k : ℕ) {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re)
    {L : ℝ} (hL : 0 < L) :
    scaledZetaRatio k s t L = (s * t / (s + t)) ^ k *
      (poleRemoved (scaled (s + t) L) ^ k /
        (poleRemoved (scaled s L) ^ k * poleRemoved (scaled t L) ^ k)) := by
  have hst : 0 < (s + t).re := by simp; linarith
  have hs0 : scaled s L ≠ 0 := Complex.ne_zero_of_re_pos (scaled_re_pos hs hL)
  have ht0 : scaled t L ≠ 0 := Complex.ne_zero_of_re_pos (scaled_re_pos ht hL)
  have hst0 : scaled (s + t) L ≠ 0 := Complex.ne_zero_of_re_pos (scaled_re_pos hst hL)
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hs' : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have ht' : t ≠ 0 := Complex.ne_zero_of_re_pos ht
  have hst' : s + t ≠ 0 := Complex.ne_zero_of_re_pos hst
  have hws := poleRemoved_ne_zero (scaled_re_pos hs hL)
  have hwt := poleRemoved_ne_zero (scaled_re_pos ht hL)
  have h1s : (1 : ℂ) + scaled s L ≠ 1 := by intro h; exact hs0 (add_eq_left.mp h)
  have h1t : (1 : ℂ) + scaled t L ≠ 1 := by intro h; exact ht0 (add_eq_left.mp h)
  have h1st : (1 : ℂ) + scaled (s + t) L ≠ 1 := by intro h; exact hst0 (add_eq_left.mp h)
  unfold scaledZetaRatio
  rw [riemannZeta_eq_inv_sub_mul h1st, riemannZeta_eq_inv_sub_mul h1s,
    riemannZeta_eq_inv_sub_mul h1t]
  simp only [add_sub_cancel_left]
  have hW (z : ℂ) : riemannZeta₁ (1 + z) = poleRemoved z := rfl
  simp only [hW]
  unfold scaled at *
  rw [inv_div, inv_div, inv_div]
  simp only [mul_pow, div_pow]
  field_simp [hL0, hs', ht', hst', hws, hwt]

/-- The local zeta scaling limit is exactly `(st/(s+t))^k`. -/
theorem tendsto_scaledZetaRatio (k : ℕ) {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    Tendsto (scaledZetaRatio k s t) atTop (𝓝 ((s * t / (s + t)) ^ k)) := by
  have hst := (tendsto_poleRemoved_scaled (s + t)).pow k
  have hss := (tendsto_poleRemoved_scaled s).pow k
  have htt := (tendsto_poleRemoved_scaled t).pow k
  have hquot := hst.div (hss.mul htt) (by simp)
  have hlim := hquot.const_mul ((s * t / (s + t)) ^ k)
  have heq : (fun L : ℝ => (s * t / (s + t)) ^ k *
      (poleRemoved (scaled (s + t) L) ^ k /
        (poleRemoved (scaled s L) ^ k * poleRemoved (scaled t L) ^ k)))
      =ᶠ[atTop] scaledZetaRatio k s t := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    exact (scaledZetaRatio_eq k hs ht hL).symm
  simpa using hlim.congr' heq

/-- For every fixed tuple, the normalized mass product evaluated at two
shrinking frequencies tends to the tuple's singular series. -/
theorem tendsto_mass_normalized_product (S : Finset ℕ) (s t : ℂ) :
    Tendsto (fun L : ℝ => ∏' p : ℕ,
      GPY.MassEulerAnalytic.factor S p (scaled s L, scaled t L)) atTop
      (𝓝 (singularSeries S : ℂ)) := by
  have hcont := (GPY.MassEulerAnalytic.eulerProduct_continuousOn S).continuousAt
    (GPY.MassEulerAnalytic.region_open.mem_nhds GPY.MassEulerAnalytic.zero_mem_region)
  have hpair : Tendsto (fun L : ℝ => (scaled s L, scaled t L)) atTop (𝓝 ((0, 0) : ℂ × ℂ)) := by
    exact (tendsto_scaled_zero s).prodMk_nhds (tendsto_scaled_zero t)
  simpa only [Function.comp_def, GPY.MassEulerAnalytic.tprod_at_zero] using hcont.tendsto.comp hpair

/-- The corresponding prime-conditioned normalized product tends to the
singular series of the augmented tuple. -/
theorem tendsto_prime_normalized_product (S : Finset ℕ) (h : ℕ) (s t : ℂ) :
    Tendsto (fun L : ℝ => ∏' p : ℕ,
      GPY.PrimeEulerAnalytic.factor S h p (scaled s L, scaled t L)) atTop
      (𝓝 (singularSeries (insert h S) : ℂ)) := by
  have hcont := (GPY.PrimeEulerAnalytic.eulerProduct_continuousOn S h).continuousAt
    (GPY.MassEulerAnalytic.region_open.mem_nhds GPY.MassEulerAnalytic.zero_mem_region)
  have hpair : Tendsto (fun L : ℝ => (scaled s L, scaled t L)) atTop (𝓝 ((0, 0) : ℂ × ℂ)) := by
    exact (tendsto_scaled_zero s).prodMk_nhds (tendsto_scaled_zero t)
  simpa only [Function.comp_def, GPY.PrimeEulerAnalytic.tprod_at_zero] using hcont.tendsto.comp hpair

/-- A rescaled unit-real-part line equals the line at `1/L`. -/
theorem scaled_unit_line (t L : ℝ) :
    scaled (line 1 t) L = line (1 / L) (t / L) := by
  simp only [scaled, line, Complex.ofReal_div, Complex.ofReal_one]
  ring

/-- Scaling commutes with addition. -/
theorem scaled_add (s t : ℂ) (L : ℝ) : scaled (s + t) L = scaled s L + scaled t L := by
  simp [scaled, add_div]

/-- The scaled raw mass Euler product converges pointwise to the singular
series times the GPY rational kernel, for every fixed tuple and frequency. -/
theorem tendsto_scaled_mass_rawProduct (S : Finset ℕ) (t u : ℝ) :
    Tendsto (fun L : ℝ => (L : ℂ) ^ S.card *
      rawProduct (massDensity S) (1 / L) (t / L) (u / L)) atTop
      (𝓝 ((singularSeries S : ℂ) *
        ((line 1 t * line 1 u) / (line 1 t + line 1 u)) ^ S.card)) := by
  let s := line 1 t
  let v := line 1 u
  have hs : 0 < s.re := by simp [s]
  have hv : 0 < v.re := by simp [v]
  have hlim := (tendsto_mass_normalized_product S s v).mul
    (tendsto_scaledZetaRatio S.card hs hv)
  have heq : (fun L : ℝ =>
      (∏' p : ℕ, GPY.MassEulerAnalytic.factor S p (scaled s L, scaled v L)) *
        scaledZetaRatio S.card s v L) =ᶠ[atTop] fun L =>
      (L : ℂ) ^ S.card * rawProduct (massDensity S) (1 / L) (t / L) (u / L) := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hcl : 0 < 1 / L := by positivity
    rw [mass_rawProduct_eq_zeta S (1 / L) (t / L) (u / L) hcl]
    simp only [scaledZetaRatio, scaled_add, scaled_unit_line, s, v]
    ring_nf
  exact hlim.congr' heq

/-- The analogous pointwise limit for the prime-conditioned raw product,
including both inside and outside shifts. -/
theorem tendsto_scaled_prime_rawProduct (S : Finset ℕ) (h : ℕ) (t u : ℝ) :
    Tendsto (fun L : ℝ => (L : ℂ) ^ GPY.PrimeEulerAnalytic.degree S h *
      rawProduct (primeDensity S h) (1 / L) (t / L) (u / L)) atTop
      (𝓝 ((singularSeries (insert h S) : ℂ) *
        ((line 1 t * line 1 u) / (line 1 t + line 1 u)) ^ GPY.PrimeEulerAnalytic.degree S h)) := by
  let s := line 1 t
  let v := line 1 u
  let k := GPY.PrimeEulerAnalytic.degree S h
  have hs : 0 < s.re := by simp [s]
  have hv : 0 < v.re := by simp [v]
  have hlim := (tendsto_prime_normalized_product S h s v).mul
    (tendsto_scaledZetaRatio k hs hv)
  have heq : (fun L : ℝ =>
      (∏' p : ℕ, GPY.PrimeEulerAnalytic.factor S h p (scaled s L, scaled v L)) *
        scaledZetaRatio k s v L) =ᶠ[atTop] fun L =>
      (L : ℂ) ^ k * rawProduct (primeDensity S h) (1 / L) (t / L) (u / L) := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hcl : 0 < 1 / L := by positivity
    rw [prime_rawProduct_eq_zeta S h (1 / L) (t / L) (u / L) hcl]
    simp only [scaledZetaRatio, scaled_add, scaled_unit_line, s, v, k]
    ring_nf
  exact hlim.congr' heq

/-- Inserting an already present shift drops the effective prime degree by
one. -/
theorem degree_inside (S : Finset ℕ) {h : ℕ} (hh : h ∈ S) :
    GPY.PrimeEulerAnalytic.degree S h = S.card - 1 := by
  simp [GPY.PrimeEulerAnalytic.degree, Finset.insert_eq_of_mem hh]

/-- Inserting a new shift leaves the effective prime degree equal to the
original tuple size. -/
theorem degree_outside (S : Finset ℕ) {h : ℕ} (hh : h ∉ S) :
    GPY.PrimeEulerAnalytic.degree S h = S.card := by
  simp [GPY.PrimeEulerAnalytic.degree, Finset.card_insert_of_notMem hh]

#print axioms tendsto_scaled_zero
#print axioms scaledZetaRatio_eq
#print axioms tendsto_scaledZetaRatio
#print axioms tendsto_mass_normalized_product
#print axioms tendsto_prime_normalized_product
#print axioms tendsto_scaled_mass_rawProduct
#print axioms tendsto_scaled_prime_rawProduct
#print axioms degree_inside
#print axioms degree_outside
end GPY.ScaledEulerPointwise
