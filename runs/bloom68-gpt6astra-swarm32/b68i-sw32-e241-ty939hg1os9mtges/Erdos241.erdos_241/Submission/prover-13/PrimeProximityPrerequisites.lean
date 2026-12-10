import Mathlib

/-!
# Checked prerequisites and exact reduction for real-input prime proximity

The zeta/Laplace input and arithmetic endpoint are proved below. The general bounded Laplace
Tauberian statement is DEFINED as a proposition, not asserted. The final prime-proximity theorem
is explicitly conditional on a proof of that proposition. There are no axioms or placeholders.
-/

open Filter Topology Complex

namespace PrimeProximity

/-- The pole of `ζ` removed by its known residue. -/
noncomputable def regularizedZeta : ℂ → ℂ :=
  Function.update (fun s : ℂ ↦ (s - 1) * riemannZeta s) 1 1

@[simp] theorem regularizedZeta_one : regularizedZeta 1 = 1 := by
  simp [regularizedZeta]

theorem regularizedZeta_eq {s : ℂ} (hs : s ≠ 1) :
    regularizedZeta s = (s - 1) * riemannZeta s := by
  simp [regularizedZeta, hs]

theorem regularizedZeta_eventuallyEq {s : ℂ} (hs : s ≠ 1) :
    regularizedZeta =ᶠ[𝓝 s] fun z : ℂ ↦ (z - 1) * riemannZeta z := by
  filter_upwards [eventually_ne_nhds hs] with z hz
  exact regularizedZeta_eq hz

theorem differentiableAt_regularizedZeta_of_ne {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ regularizedZeta s :=
  ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
    (regularizedZeta_eventuallyEq hs)

/-- This proof uses the existing zeta residue theorem, not a new meromorphic axiom. -/
theorem analyticAt_regularizedZeta (s : ℂ) : AnalyticAt ℂ regularizedZeta s := by
  by_cases hs : s = 1
  · subst s
    apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact differentiableAt_regularizedZeta_of_ne hz
    · simpa only [regularizedZeta, continuousAt_update_same] using riemannZeta_residue_one
  · exact ((analyticAt_id.sub analyticAt_const).mul (analyticOn_riemannZeta s hs)).congr
      (regularizedZeta_eventuallyEq hs).symm

theorem regularizedZeta_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : regularizedZeta s ≠ 0 := by
  by_cases h : s = 1
  · simp [h]
  · rw [regularizedZeta_eq h]
    exact mul_ne_zero (sub_ne_zero.mpr h) (riemannZeta_ne_zero_of_one_le_re hs)

theorem deriv_regularizedZeta {s : ℂ} (hs : s ≠ 1) :
    deriv regularizedZeta s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
  rw [(regularizedZeta_eventuallyEq hs).deriv_eq]
  change deriv ((fun z : ℂ ↦ z - 1) * riemannZeta) s = _
  simpa only [one_mul, id_eq] using (((hasDerivAt_id s).sub_const 1).mul
    (differentiableAt_riemannZeta hs).hasDerivAt).deriv

/-- The continuous boundary remainder for the Laplace transform of
`exp(-t) * ψ(exp t) - 1`. -/
noncomputable def psiLaplaceRemainder (z : ℂ) : ℂ :=
  -deriv regularizedZeta (1 + z) / ((1 + z) * regularizedZeta (1 + z)) - 1 / (1 + z)

theorem analyticAt_psiLaplaceRemainder {z : ℂ} (hz : 0 ≤ z.re) :
    AnalyticAt ℂ psiLaplaceRemainder z := by
  have hs : 1 ≤ (1 + z).re := by simp; linarith
  have hs0 : 1 + z ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have ha : AnalyticAt ℂ (fun w : ℂ ↦ 1 + w) z := analyticAt_const.add analyticAt_id
  have hr := (analyticAt_regularizedZeta (1 + z)).comp ha
  have hd := (analyticAt_regularizedZeta (1 + z)).deriv.comp ha
  exact (hd.neg.div (ha.mul hr) (mul_ne_zero hs0 (regularizedZeta_ne_zero hs))).sub
    (analyticAt_const.div ha hs0)

theorem continuousOn_psiLaplaceRemainder :
    ContinuousOn psiLaplaceRemainder {z : ℂ | 0 ≤ z.re} := by
  intro z hz
  exact (analyticAt_psiLaplaceRemainder hz).continuousAt.continuousWithinAt

/-- The explicit boundary remainder agrees with the expected logarithmic derivative on Re z>0. -/
theorem psiLaplaceRemainder_eq {z : ℂ} (hz : 0 < z.re) :
    psiLaplaceRemainder z =
      -deriv riemannZeta (1 + z) / ((1 + z) * riemannZeta (1 + z)) - 1 / z := by
  have hs : 1 ≤ (1 + z).re := by simp; linarith
  have hs0 : 1 + z ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  have hs1 : 1 + z ≠ 1 := by simpa using hz0
  have hζ : riemannZeta (1 + z) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs
  rw [psiLaplaceRemainder, deriv_regularizedZeta hs1, regularizedZeta_eq hs1]
  simp only [add_sub_cancel_left]
  field_simp
  ring

open MeasureTheory Finset ArithmeticFunction Asymptotics

/-- The existing Chebyshev estimate in the input format of the L-series integral formula. -/
theorem vonMangoldt_sum_bigO :
    IsBigO atTop (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, vonMangoldt k)
      (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  have heq (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, vonMangoldt k) = Chebyshev.psi n := by
    simp [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc]
  simp_rw [heq]
  refine isBigO_iff.mpr ⟨Real.log 4 + 4, Filter.Eventually.of_forall (fun n ↦ ?_)⟩
  simpa only [Real.rpow_one, Real.norm_of_nonneg (Chebyshev.psi_nonneg _), Real.norm_natCast]
    using Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)

theorem ofReal_exp_cpow (t : ℝ) (s : ℂ) :
    (Real.exp t : ℂ) ^ s = Complex.exp ((t : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.exp_ne_zero t),
    Complex.ofReal_exp, Complex.log_exp
      (by simpa using neg_lt_zero.mpr Real.pi_pos) (by simpa using Real.pi_nonneg)]

/-- Laplace's transform of the summatory von Mangoldt function in logarithmic coordinates. -/
theorem psi_laplace {s : ℂ} (hs : 1 < s.re) :
    s * (∫ t : ℝ in Set.Ioi 0,
      (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t)) =
      -deriv riemannZeta s / riemannZeta s := by
  have hI := LSeries_eq_mul_integral_of_nonneg
    (fun n : ℕ ↦ vonMangoldt n) (r := 1) zero_le_one hs vonMangoldt_sum_bigO
    (fun n ↦ vonMangoldt_nonneg (n := n))
  have hsum (x : ℝ) : (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt k : ℂ)) =
      (Chebyshev.psi x : ℂ) := by
    simp [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc]
  simp_rw [hsum] at hI
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs] at hI
  rw [hI]
  congr 1
  have hsub := integral_comp_exp_Ioi
    (fun x : ℝ ↦ (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1))) 0
  simp only [Real.exp_zero] at hsub
  rw [← hsub]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [ofReal_exp_cpow, Complex.real_smul, Complex.ofReal_exp]
  calc
    (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t) =
        (Chebyshev.psi (Real.exp t) : ℂ) *
          Complex.exp ((t : ℂ) + (t : ℂ) * (-(s + 1))) := by congr 2; ring
    _ = _ := by rw [Complex.exp_add]; ring

/-- `ψ` in logarithmic coordinates, normalized to be bounded. -/
noncomputable def psiNormalized (t : ℝ) : ℝ :=
  Chebyshev.psi (Real.exp t) * Real.exp (-t)

theorem psiNormalized_nonneg (t : ℝ) : 0 ≤ psiNormalized t := by
  exact mul_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos _).le

theorem psiNormalized_le (t : ℝ) : psiNormalized t ≤ Real.log 4 + 4 := by
  unfold psiNormalized
  calc
    Chebyshev.psi (Real.exp t) * Real.exp (-t) ≤
        ((Real.log 4 + 4) * Real.exp t) * Real.exp (-t) := by
      gcongr
      exact Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le
    _ = Real.log 4 + 4 := by rw [mul_assoc, ← Real.exp_add]; simp

theorem measurable_psiNormalized : Measurable psiNormalized := by
  have hψ : Measurable Chebyshev.psi := Chebyshev.psi_mono.measurable
  unfold psiNormalized
  fun_prop

theorem exp_mul_psiNormalized (t : ℝ) :
    Real.exp t * psiNormalized t = Chebyshev.psi (Real.exp t) := by
  unfold psiNormalized
  calc
    Real.exp t * (Chebyshev.psi (Real.exp t) * Real.exp (-t)) =
        Chebyshev.psi (Real.exp t) * (Real.exp t * Real.exp (-t)) := by ring
    _ = _ := by rw [← Real.exp_add]; simp

theorem monotone_exp_mul_psiNormalized :
    Monotone (fun t : ℝ ↦ Real.exp t * psiNormalized t) := by
  simp only [exp_mul_psiNormalized]
  exact Chebyshev.psi_mono.comp Real.exp_monotone

theorem integrableOn_psiNormalized_laplace {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (psiNormalized t : ℂ) * Complex.exp (-z * t)) (Set.Ioi 0) := by
  apply (integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0).bdd_mul
  · exact (Complex.continuous_ofReal.measurable.comp measurable_psiNormalized).aestronglyMeasurable
  · filter_upwards with t
    simpa only [Complex.norm_real, Real.norm_of_nonneg (psiNormalized_nonneg t)] using
      psiNormalized_le t

theorem psiNormalized_laplace {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Set.Ioi 0, (psiNormalized t : ℂ) * Complex.exp (-z * t)) =
      -deriv riemannZeta (1 + z) / ((1 + z) * riemannZeta (1 + z)) := by
  have hs : 1 < (1 + z).re := by simpa
  have hs0 : 1 + z ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have hI := psi_laplace hs
  have hint : (fun t : ℝ ↦ (psiNormalized t : ℂ) * Complex.exp (-z * t)) =
      (fun t : ℝ ↦ (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-(1 + z) * t)) := by
    ext t
    simp only [psiNormalized, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hint]
  apply (mul_left_cancel₀ hs0)
  rw [hI]
  field_simp

theorem psiError_laplace {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Set.Ioi 0, ((psiNormalized t : ℂ) - 1) * Complex.exp (-z * t)) =
      psiLaplaceRemainder z := by
  simp_rw [sub_mul, one_mul]
  rw [integral_sub (integrableOn_psiNormalized_laplace hz)
    (integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0),
    psiNormalized_laplace hz, integral_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0,
    psiLaplaceRemainder_eq hz]
  simp

end PrimeProximity

open Filter Topology

namespace PrimeProximity

/-- A strict increase of `θ` supplies a prime in the corresponding half-open interval. -/
theorem exists_prime_of_theta_lt {a b : ℝ}
    (h : Chebyshev.theta a < Chebyshev.theta b) :
    ∃ p : ℕ, p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  classical
  by_contra hn
  push Not at hn
  have hsub : Nat.primesLE ⌊b⌋₊ ⊆ Nat.primesLE ⌊a⌋₊ := by
    intro p hp
    rcases Nat.mem_primesLE.mp hp with ⟨hpb, hprime⟩
    have hpb' : (p : ℝ) ≤ b := (Nat.le_floor_iff' hprime.ne_zero).mp hpb
    have hpa : (p : ℝ) ≤ a := le_of_not_gt (fun hap ↦ (hn p hprime hap).not_ge hpb')
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff' hprime.ne_zero).mpr hpa, hprime⟩
  have hle : Chebyshev.theta b ≤ Chebyshev.theta a := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ ↦ Real.log_natCast_nonneg p)
  exact h.not_ge hle

/-- The endpoint required for the Bose--Chowla lower bound, conditional only on `θ(x)/x → 1`.
This theorem does not assert that the prime number theorem has been proved. -/
theorem eventually_prime_in_interval_of_theta_tendsto
    (hθ : Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ,
      p.Prime ∧ (1 - ε) * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  by_cases hεone : ε < 1
  · have hb : 0 < 1 - ε := sub_pos.mpr hεone
    have hscale : Tendsto (fun x : ℝ ↦ (1 - ε) * x) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id
    have hθscale : Tendsto (fun x : ℝ ↦ Chebyshev.theta ((1 - ε) * x) / x)
        atTop (𝓝 (1 - ε)) := by
      have ht := (hθ.comp hscale).mul_const (1 - ε)
      simp only [one_mul, Function.comp_def] at ht
      convert ht using 1
      ext x
      by_cases hx : x = 0
      · simp [hx]
      · field_simp [hx, hb.ne']
    have hdiff : Tendsto
        (fun x : ℝ ↦ (Chebyshev.theta x - Chebyshev.theta ((1 - ε) * x)) / x)
        atTop (𝓝 ε) := by
      convert hθ.sub hθscale using 1 <;> simp [sub_div]
    filter_upwards [hdiff.eventually (isOpen_Ioi.mem_nhds hε), eventually_gt_atTop (0 : ℝ)]
      with x hx hxpos
    apply exists_prime_of_theta_lt
    exact sub_pos.mp ((div_pos_iff_of_pos_right hxpos).mp hx)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    refine ⟨2, Nat.prime_two, ?_, by exact_mod_cast hx⟩
    have hxpos : 0 ≤ x := by linarith
    have hc : 1 - ε ≤ 0 := by linarith
    have : (1 - ε) * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hxpos
    norm_num
    linarith

/-- Removing higher prime powers requires only the existing `O(√x)` estimate. -/
theorem theta_tendsto_of_psi_tendsto
    (hψ : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) := by
  have hsqrt : Asymptotics.IsLittleO atTop Real.sqrt (fun x : ℝ ↦ x) := by
    apply (Asymptotics.isLittleO_iff_tendsto' (Filter.Eventually.of_forall (by simp))).mpr
    simpa only [Real.sqrt_div_self, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
  have hd := (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hsqrt).tendsto_div_nhds_zero
  have ht := hψ.sub hd
  convert ht using 1 <;> simp [Pi.sub_apply, sub_div]

/-- A reduction of prime proximity to the bounded Wiener--Ikehara conclusion for `ψ`. -/
theorem eventually_prime_in_interval_of_psi_tendsto
    (hψ : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ,
      p.Prime ∧ (1 - ε) * x < (p : ℝ) ∧ (p : ℝ) ≤ x :=
  eventually_prime_in_interval_of_theta_tendsto (theta_tendsto_of_psi_tendsto hψ) hε

end PrimeProximity

open Filter Topology MeasureTheory

namespace PrimeProximity

/-- The exact remaining Tauberian statement. This is a proposition definition, NOT an axiom
or a theorem asserting that it is true. Its proof is the remaining analytic task. -/
def BoundedLaplaceTauberianStatement : Prop :=
  ∀ (u : ℝ → ℝ) (C : ℝ) (H : ℂ → ℂ),
    Measurable u →
    (∀ t, 0 ≤ u t ∧ u t ≤ C) →
    Monotone (fun t : ℝ ↦ Real.exp t * u t) →
    ContinuousOn H {z : ℂ | 0 ≤ z.re} →
    (∀ z : ℂ, 0 < z.re →
      (∫ t : ℝ in Set.Ioi 0, ((u t : ℂ) - 1) * Complex.exp (-z * t)) = H z) →
    Tendsto u atTop (𝓝 1)

/-- Fully checked assembly, CONDITIONAL on the explicitly named missing Tauberian theorem. -/
theorem psi_tendsto_of_boundedLaplaceTauberian
    (hTauberian : BoundedLaplaceTauberianStatement) :
    Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1) := by
  have hu : Tendsto psiNormalized atTop (𝓝 1) :=
    hTauberian psiNormalized (Real.log 4 + 4) psiLaplaceRemainder
      measurable_psiNormalized
      (fun t ↦ ⟨psiNormalized_nonneg t, psiNormalized_le t⟩)
      monotone_exp_mul_psiNormalized continuousOn_psiLaplaceRemainder
      (fun _ ↦ psiError_laplace)
  apply (hu.comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp [psiNormalized, Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]

/-- Exactly the desired real-input prime-proximity theorem, with the one missing theorem visible
as an assumption rather than hidden in an axiom or placeholder. -/
theorem prime_proximity_of_boundedLaplaceTauberian
    (hTauberian : BoundedLaplaceTauberianStatement) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∃ p : ℕ,
      p.Prime ∧ (1 - ε) * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  exact Filter.eventually_atTop.mp
    (eventually_prime_in_interval_of_psi_tendsto
      (psi_tendsto_of_boundedLaplaceTauberian hTauberian) hε)

end PrimeProximity
