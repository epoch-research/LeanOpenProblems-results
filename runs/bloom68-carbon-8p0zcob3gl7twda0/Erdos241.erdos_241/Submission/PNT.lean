import Submission.Tauberian

/-!
# Prime Number Theorem and Primes in Short Intervals `((1 - δ) x, x]`

Using `Erdos241.Tauberian.newman_tauberian`, Chebyshev's bound `ψ(x) ≤ (log 4 + 4) x`, and
Mathlib's entire continuation `DirichletCharacter.LFunctionTrivChar₁ 1` together with the
nonvanishing `riemannZeta_ne_zero_of_one_le_re` on `Re s ≥ 1`, we prove:

1. `tendsto_psi_div_atTop`: `ψ(x) / x → 1` as `x → ∞`.
2. `tendsto_theta_div_atTop`: `θ(x) / x → 1` as `x → ∞`.
3. `exists_prime_in_interval`: for every `δ > 0`, eventually for all large `x : ℝ` there exists a
   prime `p : ℕ` with `(1 - δ) * x < (p : ℝ)` and `(p : ℝ) ≤ x`.
-/

namespace Erdos241.PNT

open Complex Filter MeasureTheory Real Set Topology
open scoped Chebyshev ArithmeticFunction

/-! ### Section 1: Improper Laplace integrals and analytic continuation -/

private lemma integrableOn_cexp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t)) (Ioi (0 : ℝ)) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).mono'
    (by fun_prop : Measurable fun t : ℝ ↦ Complex.exp (-z * t)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Complex.norm_exp]
  have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
  rw [hre]

private lemma integral_cexp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) :
    ∫ t : ℝ in Ioi (0 : ℝ), Complex.exp (-z * t) = 1 / z := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  let F : ℝ → ℂ := fun t ↦ -(1 / z) * Complex.exp (-z * t)
  have hcont : ContinuousWithinAt F (Ici (0 : ℝ)) 0 :=
    (by fun_prop : Continuous F).continuousWithinAt
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (Complex.exp (-z * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ -z * (u : ℂ)) (-z) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
    refine (h1.cexp.const_mul (-(1 / z))).congr_deriv ?_
    field_simp [hz_ne]
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦ ‖1 / z‖ * Real.exp (-z.re * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hz) tendsto_id)).const_mul ‖1 / z‖
    refine hlim.congr fun t ↦ ?_
    simp only [F, norm_mul, norm_neg, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (integrableOn_cexp_neg_mul_Ioi hz) htend]
  simp [F]

/-- Normalized Chebyshev error `f(t) = e^{-t} ψ(e^t) - 1`. -/
noncomputable def psiNormError (t : ℝ) : ℝ :=
  Real.exp (-t) * ψ (Real.exp t) - 1

private lemma measurable_psiNormError : Measurable psiNormError := by
  unfold psiNormError
  exact ((Real.measurable_exp.comp measurable_neg).mul
    (Chebyshev.psi_mono.measurable.comp Real.measurable_exp)).sub measurable_const

private lemma exp_neg_mul_psi_exp_nonneg (t : ℝ) :
    0 ≤ Real.exp (-t) * ψ (Real.exp t) :=
  mul_nonneg (Real.exp_pos _).le (Chebyshev.psi_nonneg _)

private lemma exp_neg_mul_psi_exp_le (t : ℝ) :
    Real.exp (-t) * ψ (Real.exp t) ≤ Real.log 4 + 4 := by
  calc Real.exp (-t) * ψ (Real.exp t)
    _ ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) :=
      mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le)
        (Real.exp_pos _).le
    _ = (Real.log 4 + 4) * (Real.exp (-t) * Real.exp t) := by ring
    _ = Real.log 4 + 4 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma abs_psiNormError_le (t : ℝ) :
    |psiNormError t| ≤ Real.log 4 + 4 := by
  have h0 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h1 : 0 ≤ Real.exp (-t) * ψ (Real.exp t) := exp_neg_mul_psi_exp_nonneg t
  have h2 : Real.exp (-t) * ψ (Real.exp t) ≤ Real.log 4 + 4 := exp_neg_mul_psi_exp_le t
  rw [psiNormError, abs_le]
  constructor <;> linarith

open scoped LSeries.notation in
private lemma LSeries_vonMangoldt_eq_mul_laplace {z : ℂ} (hz : 0 < z.re) :
    L ↗Λ (z + 1) =
      (z + 1) * ∫ t : ℝ in Ioi (0 : ℝ),
        ((Real.exp (-t) * ψ (Real.exp t) : ℝ) : ℂ) * Complex.exp (-z * t) := by
  have hs : 1 < (z + 1).re := by simp [hz]
  have hIcc_eq : ∀ m : ℕ, Finset.Icc 1 m = Finset.Ioc 0 m := by
    intro m; ext k; simp [Nat.lt_iff_add_one_le]
  have hsum_psi : ∀ m : ℕ, (∑ k ∈ Finset.Icc 1 m, Λ k) = ψ (m : ℝ) := by
    intro m
    rw [Chebyshev.psi, Nat.floor_natCast, hIcc_eq]
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Λ k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n ↦ ?_)
    rw [hsum_psi, Real.rpow_one, Real.norm_of_nonneg (Chebyshev.psi_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hL := LSeries_eq_mul_integral_of_nonneg (fun n ↦ Λ n) zero_le_one hs hO
    (fun n ↦ ArithmeticFunction.vonMangoldt_nonneg)
  have hL_congr : L ↗Λ (z + 1) = LSeries (fun n ↦ (Λ n : ℂ)) (z + 1) := rfl
  rw [hL_congr, hL]
  congr 1
  have hrew : (∫ y : ℝ in Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (Λ k : ℂ)) * (y : ℂ) ^ (-(z + 1 + 1))) =
      ∫ y : ℝ in Ioi (Real.exp 0), (ψ y : ℂ) * (y : ℂ) ^ (-(z + 2)) := by
    rw [Real.exp_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hsum : (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (Λ k : ℂ)) = (ψ y : ℂ) := by
      rw [Chebyshev.psi, hIcc_eq]
      push_cast
      rfl
    have hexp_eq : -(z + 1 + 1) = -(z + 2) := by ring
    rw [hsum, hexp_eq]
  rw [hrew, ← integral_comp_exp_Ioi (fun y : ℝ ↦ (ψ y : ℂ) * (y : ℂ) ^ (-(z + 2))) 0]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Complex.real_smul]
  have hexp_ne : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  have hlog : Complex.log (Real.exp t : ℂ) = (t : ℂ) := by
    rw [← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
  rw [Complex.cpow_def_of_ne_zero hexp_ne, hlog, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_exp, Complex.ofReal_neg]
  calc Complex.exp (t : ℂ) * ((ψ (Real.exp t) : ℂ) * Complex.exp ((t : ℂ) * -(z + 2)))
    _ = (ψ (Real.exp t) : ℂ) * (Complex.exp (t : ℂ) * Complex.exp ((t : ℂ) * -(z + 2))) := by ring
    _ = (ψ (Real.exp t) : ℂ) * Complex.exp ((t : ℂ) + (t : ℂ) * -(z + 2)) := by
      rw [← Complex.exp_add]
    _ = (ψ (Real.exp t) : ℂ) * Complex.exp (-(t : ℂ) + (-z * (t : ℂ))) := by
      congr 2; ring
    _ = (Complex.exp (-(t : ℂ)) * (ψ (Real.exp t) : ℂ)) * Complex.exp (-z * (t : ℂ)) := by
      rw [Complex.exp_add]; ring

private lemma LFunctionTrivChar_one_eq_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar 1 s = riemannZeta s := by
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs, Nat.primeFactors_one,
    Finset.prod_empty, one_mul]

/-- The entire continuation `(s - 1) ζ(s)` provided by `DirichletCharacter.LFunctionTrivChar₁ 1`. -/
private noncomputable abbrev ζ₁ : ℂ → ℂ :=
  DirichletCharacter.LFunctionTrivChar₁ 1

/-- Holomorphic extension of the Laplace transform of `psiNormError` to an open neighborhood of
`{z : ℂ | 0 ≤ z.re}`. -/
private noncomputable def laplacePsiExt (z : ℂ) : ℂ :=
  (-deriv ζ₁ (z + 1) / ζ₁ (z + 1) - 1) / (z + 1)

private def laplacePsiDomain : Set ℂ :=
  {z : ℂ | ζ₁ (z + 1) ≠ 0 ∧ z + 1 ≠ 0}

private lemma isOpen_laplacePsiDomain : IsOpen laplacePsiDomain := by
  have hζ₁_cont : Continuous ζ₁ :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous
  exact (isOpen_ne.preimage (hζ₁_cont.comp (by fun_prop))).inter
    (isOpen_ne.preimage (by fun_prop))

private lemma halfPlane_subset_laplacePsiDomain :
    {z : ℂ | 0 ≤ z.re} ⊆ laplacePsiDomain := by
  intro z hz
  change 0 ≤ z.re at hz
  have hs_re : 1 ≤ (z + 1).re := by simp [hz]
  have hs_ne_zero : z + 1 ≠ 0 := by
    intro h0
    have : (z + 1).re = 0 := by simp [h0]
    linarith
  refine ⟨?_, hs_ne_zero⟩
  rcases eq_or_ne (z + 1) 1 with hs1 | hs1
  · rw [hs1]
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [ζ₁, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
      LFunctionTrivChar_one_eq_riemannZeta hs1]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_le_re hs_re)

private lemma differentiableOn_laplacePsiExt :
    DifferentiableOn ℂ laplacePsiExt laplacePsiDomain := by
  have hζ₁ : Differentiable ℂ ζ₁ := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hζ₁' : Differentiable ℂ (deriv ζ₁) := hζ₁.deriv
  have hshift : Differentiable ℂ (fun z : ℂ ↦ z + 1) := differentiable_id.add_const 1
  have hnum : DifferentiableOn ℂ (fun z : ℂ ↦ -deriv ζ₁ (z + 1) / ζ₁ (z + 1) - 1)
      laplacePsiDomain := by
    refine (((hζ₁'.comp hshift).neg.differentiableOn).div
      ((hζ₁.comp hshift).differentiableOn) fun z hz ↦ hz.1).sub (differentiableOn_const 1)
  exact hnum.div hshift.differentiableOn fun z hz ↦ hz.2

open scoped LSeries.notation in
private lemma laplacePsiExt_eq_laplace {z : ℂ} (hz : 0 < z.re) :
    laplacePsiExt z =
      ∫ t : ℝ in Ioi (0 : ℝ), (psiNormError t : ℂ) * Complex.exp (-z * t) := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hs_gt : 1 < (z + 1).re := by simp [hz]
  have hs_ne_one : z + 1 ≠ 1 := by
    intro h
    have : z = 0 := by linear_combination h
    exact hz_ne this
  have hs_ne_zero : z + 1 ≠ 0 := by
    intro h
    have : (z + 1).re = 0 := by simp [h]
    linarith
  have hderiv_eq : deriv (DirichletCharacter.LFunctionTrivChar 1) (z + 1) =
      deriv riemannZeta (z + 1) := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_ne.mem_nhds hs_ne_one] with w hw
    exact LFunctionTrivChar_one_eq_riemannZeta hw
  have hζ_ne : riemannZeta (z + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs_gt.le
  have hlogderiv : -deriv ζ₁ (z + 1) / ζ₁ (z + 1) = L ↗Λ (z + 1) - 1 / z := by
    rw [ζ₁, DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one (n := 1) hs_ne_one,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne_one,
      hderiv_eq, LFunctionTrivChar_one_eq_riemannZeta hs_ne_one,
      ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_gt]
    have hsub : z + 1 - 1 = z := by ring
    rw [hsub]
    field_simp [hz_ne, hζ_ne]
    ring
  have hG_alg : laplacePsiExt z = L ↗Λ (z + 1) / (z + 1) - 1 / z := by
    unfold laplacePsiExt
    rw [hlogderiv]
    field_simp [hz_ne, hs_ne_zero]
    ring
  have hint₁ : IntegrableOn
      (fun t : ℝ ↦ ((Real.exp (-t) * ψ (Real.exp t) : ℝ) : ℂ) * Complex.exp (-z * t))
      (Ioi (0 : ℝ)) := by
    have hmeas : Measurable (fun t : ℝ ↦
        ((Real.exp (-t) * ψ (Real.exp t) : ℝ) : ℂ) * Complex.exp (-z * t)) :=
      (Complex.continuous_ofReal.measurable.comp
        ((Real.measurable_exp.comp measurable_neg).mul
          (Chebyshev.psi_mono.measurable.comp Real.measurable_exp))).mul (by fun_prop)
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul (Real.log 4 + 4)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_neg_mul_psi_exp_nonneg t),
      Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (exp_neg_mul_psi_exp_le t) (Real.exp_pos _).le
  have hint₂ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t)) (Ioi (0 : ℝ)) :=
    integrableOn_cexp_neg_mul_Ioi hz
  have hsub_int :
      (∫ t : ℝ in Ioi (0 : ℝ), (psiNormError t : ℂ) * Complex.exp (-z * t)) =
        (∫ t : ℝ in Ioi (0 : ℝ),
          ((Real.exp (-t) * ψ (Real.exp t) : ℝ) : ℂ) * Complex.exp (-z * t)) -
        (∫ t : ℝ in Ioi (0 : ℝ), Complex.exp (-z * t)) := by
    rw [← integral_sub hint₁ hint₂]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [psiNormError, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hG_alg, hsub_int, integral_cexp_neg_mul_Ioi hz, LSeries_vonMangoldt_eq_mul_laplace hz,
    mul_div_cancel_left₀ _ hs_ne_zero]

/-- Convergence of the improper integral `∫_0^∞ (e^{-t} ψ(e^t) - 1) dt`. -/
private lemma tendsto_integral_psiNormError :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, psiNormError t) atTop (𝓝 (laplacePsiExt 0).re) := by
  have hM : 0 < Real.log 4 + 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  exact Erdos241.Tauberian.newman_tauberian measurable_psiNormError hM
    (fun t _ ↦ abs_psiNormError_le t) isOpen_laplacePsiDomain halfPlane_subset_laplacePsiDomain
    differentiableOn_laplacePsiExt (fun z hz ↦ laplacePsiExt_eq_laplace hz)

/-! ### Section 2: Tauberian deduction of `ψ(x) ~ x`, `θ(x) ~ x`, and primes in `((1 - δ)x, x]` -/

private lemma intervalIntegrable_psiNormError (a b : ℝ) :
    IntervalIntegrable psiNormError volume a b := by
  refine (intervalIntegrable_const (c := Real.log 4 + 4)).mono_fun'
    measurable_psiNormError.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs]
  exact abs_psiNormError_le t

private lemma tendsto_exp_neg_mul_psi_exp :
    Tendsto (fun T : ℝ ↦ Real.exp (-T) * ψ (Real.exp T)) atTop (𝓝 1) := by
  let h : ℝ → ℝ := fun T ↦ Real.exp (-T) * ψ (Real.exp T)
  let J : ℝ → ℝ := fun T ↦ ∫ t in (0 : ℝ)..T, psiNormError t
  have hJ : Tendsto J atTop (𝓝 (laplacePsiExt 0).re) := tendsto_integral_psiNormError
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · -- Lower bound: eventually `b < h T` for any `b < 1`
    let ε : ℝ := 1 - b
    have hε : 0 < ε := sub_pos.mpr hb
    let δ : ℝ := min (ε / 4) (1 / 4)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
    have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
    have hshift : Tendsto (fun T : ℝ ↦ J T - J (T - δ)) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using
        hJ.sub (hJ.comp (tendsto_atTop_add_const_right atTop (-δ) tendsto_id))
    have hev := (tendsto_order.mp hshift).1 (-δ ^ 2) (by nlinarith)
    filter_upwards [eventually_ge_atTop δ, hev] with T hT hdiff
    have hadj : J (T - δ) + ∫ t in (T - δ)..T, psiNormError t = J T :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_psiNormError 0 (T - δ)) (intervalIntegrable_psiNormError (T - δ) T)
    have hint_eq : J T - J (T - δ) = ∫ t in (T - δ)..T, psiNormError t := by linarith
    have hint_le : ∫ t in (T - δ)..T, psiNormError t ≤ δ * (Real.exp δ * h T - 1) := by
      have hpt : ∀ t ∈ Icc (T - δ) T, psiNormError t ≤ Real.exp δ * h T - 1 := by
        intro t ht
        unfold psiNormError
        refine sub_le_sub_right ?_ 1
        have hmono : ψ (Real.exp t) ≤ ψ (Real.exp T) :=
          Chebyshev.psi_mono (Real.exp_le_exp.mpr ht.2)
        have hexp_le : Real.exp (-t) ≤ Real.exp δ * Real.exp (-T) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [ht.1])
        calc Real.exp (-t) * ψ (Real.exp t)
          _ ≤ (Real.exp δ * Real.exp (-T)) * ψ (Real.exp T) :=
            mul_le_mul hexp_le hmono (Chebyshev.psi_nonneg _) (by positivity)
          _ = Real.exp δ * h T := by ring
      calc ∫ t in (T - δ)..T, psiNormError t
        _ ≤ ∫ _ in (T - δ)..T, (Real.exp δ * h T - 1) :=
          intervalIntegral.integral_mono_on (by linarith)
            (intervalIntegrable_psiNormError (T - δ) T) intervalIntegrable_const hpt
        _ = δ * (Real.exp δ * h T - 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
    have h1 : 1 - δ < Real.exp δ * h T := by
      have : -δ ^ 2 < δ * (Real.exp δ * h T - 1) := by linarith
      nlinarith
    have hexp_bound : (1 - δ) * Real.exp δ ≤ 1 := by
      calc (1 - δ) * Real.exp δ
        _ ≤ Real.exp (-δ) * Real.exp δ :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-δ)]) (Real.exp_pos δ).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hh_nonneg : 0 ≤ h T := exp_neg_mul_psi_exp_nonneg T
    have h2 : (1 - δ) ^ 2 < h T := by
      calc (1 - δ) ^ 2
        _ = (1 - δ) * (1 - δ) := sq _
        _ < (1 - δ) * (Real.exp δ * h T) := mul_lt_mul_of_pos_left h1 (by linarith)
        _ = ((1 - δ) * Real.exp δ) * h T := by ring
        _ ≤ 1 * h T := mul_le_mul_of_nonneg_right hexp_bound hh_nonneg
        _ = h T := one_mul _
    nlinarith
  · -- Upper bound: eventually `h T < b` for any `1 < b`
    let ε : ℝ := b - 1
    have hε : 0 < ε := sub_pos.mpr hb
    let δ : ℝ := min (1 / 2) (ε / (4 + ε))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_eps : δ * (4 + ε) ≤ ε := by
      have : δ ≤ ε / (4 + ε) := min_le_right _ _
      rwa [le_div_iff₀ (by positivity)] at this
    have hshift : Tendsto (fun T : ℝ ↦ J (T + δ) - J T) atTop (𝓝 0) := by
      simpa [sub_self] using (hJ.comp (tendsto_atTop_add_const_right atTop δ tendsto_id)).sub hJ
    have hev := (tendsto_order.mp hshift).2 (δ ^ 2) (by positivity)
    filter_upwards [hev] with T hdiff
    have hadj : J T + ∫ t in T..(T + δ), psiNormError t = J (T + δ) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_psiNormError 0 T) (intervalIntegrable_psiNormError T (T + δ))
    have hint_eq : J (T + δ) - J T = ∫ t in T..(T + δ), psiNormError t := by linarith
    have hint_ge : δ * ((1 - δ) * h T - 1) ≤ ∫ t in T..(T + δ), psiNormError t := by
      have hpt : ∀ t ∈ Icc T (T + δ), (1 - δ) * h T - 1 ≤ psiNormError t := by
        intro t ht
        unfold psiNormError
        refine sub_le_sub_right ?_ 1
        have hmono : ψ (Real.exp T) ≤ ψ (Real.exp t) :=
          Chebyshev.psi_mono (Real.exp_le_exp.mpr ht.1)
        have hexp_ge : (1 - δ) * Real.exp (-T) ≤ Real.exp (-t) := by
          calc (1 - δ) * Real.exp (-T)
            _ ≤ Real.exp (-δ) * Real.exp (-T) :=
              mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-δ)])
                (Real.exp_pos _).le
            _ = Real.exp (-(T + δ)) := by rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
        calc (1 - δ) * h T
          _ = ((1 - δ) * Real.exp (-T)) * ψ (Real.exp T) := by ring
          _ ≤ Real.exp (-t) * ψ (Real.exp t) :=
            mul_le_mul hexp_ge hmono (Chebyshev.psi_nonneg _) (Real.exp_pos _).le
      calc δ * ((1 - δ) * h T - 1)
        _ = ∫ _ in T..(T + δ), ((1 - δ) * h T - 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        _ ≤ ∫ t in T..(T + δ), psiNormError t :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (intervalIntegrable_psiNormError T (T + δ)) hpt
    have h1 : (1 - δ) * h T < 1 + δ := by
      have : δ * ((1 - δ) * h T - 1) < δ ^ 2 := by linarith
      nlinarith
    have h2 : 1 + δ < (1 - δ) * b := by
      have hb_eq : b = 1 + ε := by ring
      rw [hb_eq]
      nlinarith
    nlinarith

/-- **Prime Number Theorem (ψ form)**: `ψ(x) / x → 1` as `x → ∞`. -/
theorem tendsto_psi_div_atTop :
    Tendsto (fun x : ℝ ↦ ψ x / x) atTop (𝓝 1) := by
  have hcomp := tendsto_exp_neg_mul_psi_exp.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, Real.exp_neg, Real.exp_log hx, inv_mul_eq_div]

/-- **Prime Number Theorem (θ form)**: `θ(x) / x → 1` as `x → ∞`. -/
theorem tendsto_theta_div_atTop :
    Tendsto (fun x : ℝ ↦ θ x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hsqrt_atTop : Tendsto Real.sqrt atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).congr fun x ↦ (Real.sqrt_eq_rpow x).symm
  have hdiff_zero : Tendsto (fun x : ℝ ↦ (ψ x - θ x) / x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := C)).div_atTop hsqrt_atTop) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      calc (ψ x - θ x) / x
        _ ≤ (C * Real.sqrt x) / x := div_le_div_of_nonneg_right (hC x) hx.le
        _ = (C * Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by
          rw [Real.mul_self_sqrt hx.le]
        _ = C / Real.sqrt x :=
          mul_div_mul_right C (Real.sqrt x) (Real.sqrt_pos.mpr hx).ne'
  have hsub := tendsto_psi_div_atTop.sub hdiff_zero
  rw [sub_zero] at hsub
  refine hsub.congr fun x ↦ ?_
  ring

/-- **Primes in short intervals `((1 - δ) x, x]`**:
For every `δ > 0`, for all sufficiently large `x : ℝ`, there exists a prime `p : ℕ` with
`(1 - δ) * x < (p : ℝ)` and `(p : ℝ) ≤ x`. -/
theorem exists_prime_in_interval {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (1 - δ) * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by positivity)
  have hδ'_le_half : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have h1m_pos : 0 < 1 - δ' := by linarith
  let η : ℝ := δ' / 3
  have hη_pos : 0 < η := by positivity
  have h_upper : ∀ᶠ x : ℝ in atTop, θ ((1 - δ') * x) / ((1 - δ') * x) < 1 + η :=
    (tendsto_id.const_mul_atTop h1m_pos).eventually
      ((tendsto_order.mp tendsto_theta_div_atTop).2 (1 + η) (by linarith))
  have h_lower : ∀ᶠ x : ℝ in atTop, 1 - η < θ x / x :=
    (tendsto_order.mp tendsto_theta_div_atTop).1 (1 - η) (by linarith)
  filter_upwards [eventually_gt_atTop (0 : ℝ), h_upper, h_lower] with x hx hup hlow
  have hy_pos : 0 < (1 - δ') * x := mul_pos h1m_pos hx
  have hθ_lt : θ ((1 - δ') * x) < (1 + η) * ((1 - δ') * x) :=
    (div_lt_iff₀ hy_pos).mp hup
  have hθ_gt : (1 - η) * x < θ x :=
    (lt_div_iff₀ hx).mp hlow
  have hgap : (1 + η) * ((1 - δ') * x) < (1 - η) * x := by
    have hcoeff : (1 + η) * (1 - δ') < 1 - η := by
      simp only [η]
      nlinarith
    calc (1 + η) * ((1 - δ') * x)
      _ = ((1 + η) * (1 - δ')) * x := by ring
      _ < (1 - η) * x := mul_lt_mul_of_pos_right hcoeff hx
  have hθ_strict : θ ((1 - δ') * x) < θ x := by linarith
  by_contra! hno
  have hsub : (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc 0 ⌊(1 - δ') * x⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    by_contra! hgt
    have hp_gt : (1 - δ') * x < (p : ℝ) := Nat.lt_of_floor_lt hgt
    have hp_le : (p : ℝ) ≤ x := (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hx.le)
    have hp_gt_orig : (1 - δ) * x < (p : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hx.le) hp_gt
    linarith [hno p hp.2 hp_gt_orig]
  have hθ_le : θ x ≤ θ ((1 - δ') * x) := by
    unfold Chebyshev.theta
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
      Real.log_nonneg (by
        simp only [Finset.mem_filter] at hp
        exact_mod_cast hp.2.one_le)
  linarith

end Erdos241.PNT
