import Submission.GPY.EulerAbsolute

/-!
# The infinite raw GPY Euler product on a fixed positive line

Enlarging the finite primorial cutoff and using absolute convergence permits
a dominated-convergence passage to the infinite unnormalized Euler product
inside the exact double Mellin integral.  All limits here are for fixed
`R`, tuple and positive vertical line.  No scaling limit or uniform GPY
local asymptotic is asserted.
-/

open Complex Filter Set MeasureTheory Real Finset
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.EulerLimit
open GPY.EulerAbsolute GPY.VerticalKernel GPY.LocalIntegral GPY.ExtendEulerCutoff
open GPY.SelbergBridge GPY.GenericDiagonal GPY.DivisorExpansion GPY.RootDensity
open GPY.Unweighted GPY.ErrorMultiplicity GPY.FullLocalDiagonal

/-- The raw product over all prime moduli, with nonprimes contributing one. -/
noncomputable def rawProduct (ν : ArithmeticFunction ℝ) (c t u : ℝ) : ℂ :=
  ∏' p : ℕ, rawFactor ν p (line c t) (line c u)

/-- The finite raw product over the primes up to `M`. -/
noncomputable def rawCutoff (ν : ArithmeticFunction ℝ) (c : ℝ) (M : ℕ) (t u : ℝ) : ℂ :=
  ∏ p ∈ (primorial M).primeFactors,
    (1 - (ν p : ℂ) * (p : ℂ) ^ (-line c t) -
      (ν p : ℂ) * (p : ℂ) ^ (-line c u) +
        (ν p : ℂ) * (p : ℂ) ^ (-(line c t + line c u)))

theorem rawCutoff_eq_range (ν : ArithmeticFunction ℝ) (c : ℝ) (M : ℕ) (t u : ℝ) :
    rawCutoff ν c M t u =
      ∏ p ∈ Finset.range (M + 1), rawFactor ν p (line c t) (line c u) := by
  classical
  rw [rawCutoff, primeFactors_primorial, Nat.primesLE_eq_filter_range, Finset.prod_filter]
  rfl

/-- The finite raw products converge pointwise to the absolutely convergent
infinite raw product. -/
theorem tendsto_rawCutoff (ν : ArithmeticFunction ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) (t u : ℝ) :
    Tendsto (fun M : ℕ => rawCutoff ν c M t u) atTop (𝓝 (rawProduct ν c t u)) := by
  have h := (multipliable_rawFactor ν C c hC hc hν t u).tendsto_prod_tprod_nat
  have h' := h.comp (Filter.tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, rawProduct, rawCutoff_eq_range] using h'

/-- Each finite product is uniformly bounded over both imaginary variables. -/
theorem norm_rawCutoff_le (ν : ArithmeticFunction ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) (M : ℕ) (t u : ℝ) :
    ‖rawCutoff ν c M t u‖ ≤ productBound C c := by
  rw [rawCutoff_eq_range]
  exact norm_rawFactor_prod_le ν C c hC hc hν _ t u

/-- The infinite product obeys the same fixed-line bound. -/
theorem norm_rawProduct_le (ν : ArithmeticFunction ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) (t u : ℝ) :
    ‖rawProduct ν c t u‖ ≤ productBound C c := by
  apply le_of_tendsto ((tendsto_rawCutoff ν C c hC hc hν t u).norm)
  filter_upwards [] with M
  exact norm_rawCutoff_le ν C c hC hc hν M t u

/-- A raw factor varies continuously in the two imaginary coordinates. -/
theorem rawFactor_continuous (ν : ArithmeticFunction ℝ) (p : ℕ) (c : ℝ) :
    Continuous (fun z : ℝ × ℝ => rawFactor ν p (line c z.1) (line c z.2)) := by
  classical
  by_cases hp : p.Prime
  · have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hline := line_continuous c
    have ha : Continuous (fun z : ℝ × ℝ => line c z.1) := hline.comp continuous_fst
    have hb : Continuous (fun z : ℝ × ℝ => line c z.2) := hline.comp continuous_snd
    have hpa : Continuous (fun z : ℝ × ℝ => (p : ℂ) ^ (-line c z.1)) :=
      ha.neg.const_cpow (Or.inl hp0)
    have hpb : Continuous (fun z : ℝ × ℝ => (p : ℂ) ^ (-line c z.2)) :=
      hb.neg.const_cpow (Or.inl hp0)
    have hpc : Continuous (fun z : ℝ × ℝ => (p : ℂ) ^ (-(line c z.1 + line c z.2))) :=
      (ha.add hb).neg.const_cpow (Or.inl hp0)
    simpa only [rawFactor, if_pos hp, Pi.add_def, Pi.sub_def, Pi.mul_def] using
      ((continuous_const.sub (continuous_const.mul hpa)).sub (continuous_const.mul hpb)).add
        (continuous_const.mul hpc)
  · simpa [rawFactor, hp] using (continuous_const : Continuous (fun _ : ℝ × ℝ => (1 : ℂ)))

theorem rawCutoff_continuous (ν : ArithmeticFunction ℝ) (c : ℝ) (M : ℕ) :
    Continuous (fun z : ℝ × ℝ => rawCutoff ν c M z.1 z.2) := by
  simp_rw [rawCutoff_eq_range]
  exact continuous_finsetProd _ (fun p hp => rawFactor_continuous ν p c)

/-- The infinite raw product is measurable, as a pointwise limit of finite
continuous products. -/
theorem rawProduct_measurable (ν : ArithmeticFunction ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    Measurable (fun z : ℝ × ℝ => rawProduct ν c z.1 z.2) := by
  apply measurable_of_tendsto_metrizable (fun M => (rawCutoff_continuous ν c M).measurable)
  apply tendsto_pi_nhds.mpr
  intro z
  exact tendsto_rawCutoff ν C c hC hc hν z.1 z.2

/-- The infinite-product analogue of the finite Euler integrand. -/
noncomputable def infiniteIntegrand (R m : ℕ) (c : ℝ) (ν : ArithmeticFunction ℝ)
    (t u : ℝ) : ℂ :=
  kernel m c ((1 : ℝ) / (R : ℝ)) t * kernel m c ((1 : ℝ) / (R : ℝ)) u *
    rawProduct ν c t u

theorem kernel_one_div_nat (R m : ℕ) (c t : ℝ) :
    kernel m c ((1 : ℝ) / (R : ℝ)) t =
      (R : ℂ) ^ (line c t) * (line c t)⁻¹ ^ (m + 1) := by
  simpa only [line, Nat.cast_one, Complex.one_cpow, mul_one] using
    kernel_nat_ratio m c t R 1

/-- Separate the two vertical kernels from the finite Euler product. -/
theorem finiteEulerIntegrand_eq (R m M : ℕ) (c : ℝ) (ν : ArithmeticFunction ℝ) (t u : ℝ) :
    finiteEulerIntegrand R m c (primorial M) ν t u =
      kernel m c ((1 : ℝ) / (R : ℝ)) t * kernel m c ((1 : ℝ) / (R : ℝ)) u *
        rawCutoff ν c M t u := by
  rw [kernel_one_div_nat, kernel_one_div_nat]
  unfold finiteEulerIntegrand rawCutoff line
  ring

/-- Pointwise convergence of the integrands on the fixed line. -/
theorem tendsto_finiteEulerIntegrand (R m : ℕ) (ν : ArithmeticFunction ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) (t u : ℝ) :
    Tendsto (fun M : ℕ => finiteEulerIntegrand R m c (primorial M) ν t u)
      atTop (𝓝 (infiniteIntegrand R m c ν t u)) := by
  simp_rw [finiteEulerIntegrand_eq]
  exact (tendsto_rawCutoff ν C c hC hc hν t u).const_mul _

/-- An integrable separable majorant on the product of two vertical lines. -/
noncomputable def integralBound (R m : ℕ) (C c : ℝ) (z : ℝ × ℝ) : ℝ :=
  productBound C c * (‖kernel m c ((1 : ℝ) / (R : ℝ)) z.1‖ *
    ‖kernel m c ((1 : ℝ) / (R : ℝ)) z.2‖)

theorem integralBound_integrable (R m : ℕ) (hR : 0 < R) (hm : 0 < m)
    (C c : ℝ) (hc : 0 < c) :
    Integrable (integralBound R m C c) (volume.prod volume) := by
  have hx : 0 < (1 : ℝ) / (R : ℝ) := by positivity
  have hk := (kernel_integrable m hm c _ hc hx).norm
  exact (hk.mul_prod hk).const_mul _

theorem norm_finiteEulerIntegrand_le (R m M : ℕ) (ν : ArithmeticFunction ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) (z : ℝ × ℝ) :
    ‖finiteEulerIntegrand R m c (primorial M) ν z.1 z.2‖ ≤ integralBound R m C c z := by
  rw [finiteEulerIntegrand_eq, norm_mul, norm_mul]
  have hb := norm_rawCutoff_le ν C c hC hc hν M z.1 z.2
  unfold integralBound
  have hmul := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (norm_nonneg (kernel m c ((1 : ℝ) / (R : ℝ)) z.1))
      (norm_nonneg (kernel m c ((1 : ℝ) / (R : ℝ)) z.2)))
  nlinarith

theorem norm_infiniteIntegrand_le (R m : ℕ) (ν : ArithmeticFunction ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) (z : ℝ × ℝ) :
    ‖infiniteIntegrand R m c ν z.1 z.2‖ ≤ integralBound R m C c z := by
  apply le_of_tendsto ((tendsto_finiteEulerIntegrand R m ν C c hC hc hν z.1 z.2).norm)
  filter_upwards [] with M
  exact norm_finiteEulerIntegrand_le R m M ν C c hC hc hν z

/-- A finite integrand is continuous in the two vertical coordinates. -/
theorem finiteEulerIntegrand_continuous (R m M : ℕ) (hR : 0 < R)
    (c : ℝ) (hc : 0 < c) (ν : ArithmeticFunction ℝ) :
    Continuous (fun z : ℝ × ℝ => finiteEulerIntegrand R m c (primorial M) ν z.1 z.2) := by
  simp_rw [finiteEulerIntegrand_eq]
  have hx : 0 < (1 : ℝ) / (R : ℝ) := by positivity
  have hk := kernel_continuous m c ((1 : ℝ) / (R : ℝ)) hc hx
  exact ((hk.comp continuous_fst).mul (hk.comp continuous_snd)).mul (rawCutoff_continuous ν c M)

theorem finiteEulerIntegrand_integrable (R m M : ℕ) (hR : 0 < R) (hm : 0 < m)
    (ν : ArithmeticFunction ℝ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    Integrable (fun z : ℝ × ℝ => finiteEulerIntegrand R m c (primorial M) ν z.1 z.2)
      (volume.prod volume) := by
  exact (integralBound_integrable R m hR hm C c hc).mono'
    (finiteEulerIntegrand_continuous R m M hR c hc ν).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_finiteEulerIntegrand_le R m M ν C c hC hc hν))

theorem infiniteIntegrand_integrable (R m : ℕ) (hR : 0 < R) (hm : 0 < m)
    (ν : ArithmeticFunction ℝ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    Integrable (fun z : ℝ × ℝ => infiniteIntegrand R m c ν z.1 z.2) (volume.prod volume) := by
  have hx : 0 < (1 : ℝ) / (R : ℝ) := by positivity
  have hk := kernel_continuous m c ((1 : ℝ) / (R : ℝ)) hc hx
  have hmeas : Measurable (fun z : ℝ × ℝ => infiniteIntegrand R m c ν z.1 z.2) := by
    unfold infiniteIntegrand
    exact (((hk.comp continuous_fst).mul (hk.comp continuous_snd)).measurable.mul
      (rawProduct_measurable ν C c hC hc hν))
  exact (integralBound_integrable R m hR hm C c hc).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_infiniteIntegrand_le R m ν C c hC hc hν))

/-- Dominated convergence justifies taking the enlarged prime cutoff to
infinity under the double integral, on every fixed positive line. -/
theorem tendsto_double_euler_integral (R m : ℕ) (hR : 0 < R) (hm : 0 < m)
    (ν : ArithmeticFunction ℝ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    Tendsto (fun M : ℕ => ∫ t : ℝ, ∫ u : ℝ,
      finiteEulerIntegrand R m c (primorial M) ν t u) atTop
      (𝓝 (∫ t : ℝ, ∫ u : ℝ, infiniteIntegrand R m c ν t u)) := by
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume.prod volume)
    (integralBound R m C c)
    (fun M => (finiteEulerIntegrand_continuous R m M hR c hc ν).aestronglyMeasurable)
    (integralBound_integrable R m hR hm C c hc)
    (fun M => Filter.Eventually.of_forall (norm_finiteEulerIntegrand_le R m M ν C c hC hc hν))
    (Filter.Eventually.of_forall (fun z => tendsto_finiteEulerIntegrand R m ν C c hC hc hν z.1 z.2))
  have heach (M : ℕ) : (∫ z : ℝ × ℝ, finiteEulerIntegrand R m c (primorial M) ν z.1 z.2
      ∂(volume.prod volume)) = ∫ t : ℝ, ∫ u : ℝ, finiteEulerIntegrand R m c (primorial M) ν t u :=
    integral_prod _ (finiteEulerIntegrand_integrable R m M hR hm ν C c hC hc hν)
  have hinf : (∫ z : ℝ × ℝ, infiniteIntegrand R m c ν z.1 z.2 ∂(volume.prod volume)) =
      ∫ t : ℝ, ∫ u : ℝ, infiniteIntegrand R m c ν t u :=
    integral_prod _ (infiniteIntegrand_integrable R m hR hm ν C c hC hc hν)
  simpa only [heach, hinf] using hlim

/-- Exact infinite-Euler double integral for the GPY local quadratic form,
valid for any multiplicative density with a prime `C/p` bound. -/
theorem quadratic_eq_infinite_euler_integral (R ell : ℕ) (S : Finset ℕ)
    (hR : 0 < R) (hdeg : 0 < S.card + ell)
    (ν : ArithmeticFunction ℝ) (hνmult : ν.IsMultiplicative) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    (localQuadratic (primorial R) ν (paddedWeight R (gpyCoefficient R ell S)) : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ t : ℝ, ∫ u : ℝ, infiniteIntegrand R (S.card + ell) c ν t u := by
  let A : ℂ := (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
  let Q : ℂ := (localQuadratic (primorial R) ν (paddedWeight R (gpyCoefficient R ell S)) : ℂ)
  have heach : ∀ᶠ M : ℕ in atTop,
      A * (∫ t : ℝ, ∫ u : ℝ,
        finiteEulerIntegrand R (S.card + ell) c (primorial M) ν t u) = Q := by
    filter_upwards [eventually_ge_atTop R] with M hM
    have hq := quadratic_eq_double_euler_integral_general R ell S hR hdeg c hc
      (primorial M) (squarefree_primorial M) ν hνmult
    rw [← quadratic_primorial_extend R M hM ν (gpyCoefficient R ell S)] at hq
    exact hq.symm
  have hconst : Tendsto (fun M : ℕ => A * (∫ t : ℝ, ∫ u : ℝ,
      finiteEulerIntegrand R (S.card + ell) c (primorial M) ν t u)) atTop (𝓝 Q) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [heach] with M hM
    exact hM.symm
  have hlim := (tendsto_double_euler_integral R (S.card + ell) hR hdeg ν C c hC hc hν).const_mul A
  exact tendsto_nhds_unique hconst hlim

/-- The actual unweighted GPY local form is an exact double integral of its
infinite Euler product on any fixed positive line. -/
theorem mass_eq_infinite_euler_integral (R ell : ℕ) (S : Finset ℕ)
    (hR : 0 < R) (hdeg : 0 < S.card + ell) (c : ℝ) (hc : 0 < c) :
    (unweightedMain 1 R S (gpyCoefficient R ell S) : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ t : ℝ, ∫ u : ℝ, infiniteIntegrand R (S.card + ell) c (massDensity S) t u := by
  have hq : unweightedMain 1 R S (gpyCoefficient R ell S) =
      localQuadratic (primorial R) (massDensity S) (paddedWeight R (gpyCoefficient R ell S)) := by
    rw [unweightedMain_eq_primorial R S _ (gpyCoefficient_squarefree_support R ell S)]
    rfl
  rw [hq]
  exact quadratic_eq_infinite_euler_integral R ell S hR hdeg (massDensity S)
    (massDensity_multiplicative S) (S.card : ℝ) c (Nat.cast_nonneg _) hc
      (fun p hp => massDensity_prime_norm_le S hp)

/-- The actual prime-conditioned GPY local form has the analogous exact
infinite-product integral, for both inside and outside shifts. -/
theorem prime_eq_infinite_euler_integral (R ell h : ℕ) (S : Finset ℕ)
    (hR : 0 < R) (hdeg : 0 < S.card + ell) (c : ℝ) (hc : 0 < c) :
    (GPY.BVQuantitative.primeLocalMain 1 R ell h S : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ t : ℝ, ∫ u : ℝ, infiniteIntegrand R (S.card + ell) c (primeDensity S h) t u := by
  change (GPY.FinitePrimePositive.primeLocalForm R h S (gpyCoefficient R ell S) : ℂ) = _
  rw [primeLocalForm_eq_primorial R h S _ (gpyCoefficient_squarefree_support R ell S)]
  exact quadratic_eq_infinite_euler_integral R ell S hR hdeg (primeDensity S h)
    (primeDensity_multiplicative S h) (2 * (S.card : ℝ)) c (by positivity) hc
      (fun p hp => primeDensity_prime_norm_le S h hp)

#print axioms tendsto_rawCutoff
#print axioms rawProduct_measurable
#print axioms infiniteIntegrand_integrable
#print axioms tendsto_double_euler_integral
#print axioms quadratic_eq_infinite_euler_integral
#print axioms mass_eq_infinite_euler_integral
#print axioms prime_eq_infinite_euler_integral
end GPY.EulerLimit
