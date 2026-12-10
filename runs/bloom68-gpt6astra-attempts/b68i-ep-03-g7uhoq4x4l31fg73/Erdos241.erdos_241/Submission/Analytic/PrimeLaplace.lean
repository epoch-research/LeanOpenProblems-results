import FormalConjecturesUtil

/-!
# The prime Laplace-transform input

This file supplies the bounded, one-sided function and continuous boundary remainder
used in the all-index lower-bound approach to Erdős 241.  It is independent of
`Submission` and does not assert the conjectured upper bound.
-/

open MeasureTheory Filter Set Complex ArithmeticFunction Asymptotics
open scoped Topology

namespace Erdos241.Analytic

/-- The von Mangoldt Dirichlet series. -/
noncomputable def F (s : ℂ) : ℂ := LSeries (fun n ↦ (vonMangoldt n : ℂ)) s

/-- The residue-class remainder for the unique class modulo one. -/
noncomputable def R : ℂ → ℂ :=
  vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1)

theorem continuousOn_R : ContinuousOn R {s : ℂ | 1 ≤ s.re} :=
  vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1)

theorem R_eq {s : ℂ} (hs : 1 < s.re) : R s = F s - 1 / (s - 1) := by
  have hres : vonMangoldt.residueClass (1 : ZMod 1) = fun n ↦ vonMangoldt n := by
    funext n
    simp [vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) (1 : ZMod 1)]
  simpa [R, F, hres] using
    vonMangoldt.eqOn_LFunctionResidueClassAux (a := (1 : ZMod 1)) isUnit_one hs

/-- The normalized summatory function, extended by zero to the negative half-line. -/
noncomputable def B (t : ℝ) : ℝ :=
  if 0 ≤ t then Real.exp (-t) * Chebyshev.psi (Real.exp t) else 0

/-- Subtract the unit step function from the normalized summatory function. -/
noncomputable def b (t : ℝ) : ℂ :=
  (B t : ℂ) - if 0 ≤ t then 1 else 0

/-- The boundary extension of the Laplace transform of `b`. -/
noncomputable def G (z : ℂ) : ℂ := (R (1 + z) - 1) / (1 + z)

theorem B_eq_div {t : ℝ} (ht : 0 ≤ t) :
    B t = Chebyshev.psi (Real.exp t) / Real.exp t := by
  simp [B, ht, Real.exp_neg, div_eq_mul_inv, mul_comm]

theorem measurable_B : Measurable B := by
  exact Measurable.ite measurableSet_Ici
    ((Real.measurable_exp.comp measurable_neg).mul
      (Chebyshev.psi_mono.measurable.comp Real.measurable_exp)) measurable_const

theorem measurable_b : Measurable b := by
  exact (Complex.measurable_ofReal.comp measurable_B).sub
    (Measurable.ite measurableSet_Ici measurable_const measurable_const)

theorem aestronglyMeasurable_b : AEStronglyMeasurable b :=
  measurable_b.aestronglyMeasurable

theorem B_nonneg (t : ℝ) : 0 ≤ B t := by
  unfold B
  split_ifs <;> positivity

theorem B_le (t : ℝ) : B t ≤ Real.log 4 + 4 := by
  by_cases ht : 0 ≤ t
  · rw [B_eq_div ht]
    exact (div_le_iff₀ (Real.exp_pos t)).2
      (Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le)
  · simp only [B, if_neg ht]
    positivity

theorem norm_b_le (t : ℝ) : ‖b t‖ ≤ Real.log 4 + 5 := by
  have hstep : ‖(if 0 ≤ t then 1 else 0 : ℂ)‖ ≤ (1 : ℝ) := by
    split_ifs <;> norm_num
  calc
    ‖b t‖ ≤ ‖(B t : ℂ)‖ + ‖(if 0 ≤ t then 1 else 0 : ℂ)‖ := norm_sub_le _ _
    _ ≤ (Real.log 4 + 4) + 1 := add_le_add (by simpa [abs_of_nonneg (B_nonneg t)] using B_le t) hstep
    _ = Real.log 4 + 5 := by ring

theorem b_bounded : ∃ C : ℝ, ∀ t, ‖b t‖ ≤ C := ⟨_, norm_b_le⟩

theorem b_eq_zero_of_neg (t : ℝ) (ht : t < 0) : b t = 0 := by
  simp [b, B, not_le.mpr ht]

theorem one_add_ne_zero {z : ℂ} (hz : 0 ≤ z.re) : 1 + z ≠ 0 := by
  apply Complex.ne_zero_of_re_pos
  simpa using (show 0 < 1 + z.re by linarith)

theorem continuousOn_G : ContinuousOn G {z : ℂ | 0 ≤ z.re} := by
  apply ContinuousOn.div
    ((continuousOn_R.comp (continuous_const.add continuous_id).continuousOn
      (fun z hz ↦ by simpa using hz)).sub continuousOn_const)
    (continuous_const.add continuous_id).continuousOn
  exact fun z hz ↦ one_add_ne_zero hz

/-- Align the summatory function with the partial sums in `LSeries.SumCoeff`. -/
theorem psi_eq_sum_Icc_one (x : ℝ) :
    Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n := by
  rw [Chebyshev.psi_eq_sum_Icc,
    ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊x⌋₊)]
  simp

/-- Chebyshev's bound supplies the growth hypothesis for summation by parts. -/
theorem vonMangoldt_sum_isBigO :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, vonMangoldt k) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (Real.log 4 + 4)
  filter_upwards with n
  have heq : (∑ k ∈ Finset.Icc 1 n, vonMangoldt k) = Chebyshev.psi (n : ℝ) := by
    simp [psi_eq_sum_Icc_one]
  rw [heq, Real.rpow_one, Real.norm_of_nonneg (Chebyshev.psi_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)

theorem F_eq_mul_integral {s : ℂ} (hs : 1 < s.re) :
    F s = s * ∫ x in Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  simpa [F, ← Complex.ofReal_sum, ← psi_eq_sum_Icc_one] using
    LSeries_eq_mul_integral_of_nonneg (fun n ↦ vonMangoldt n) (r := 1)
      (by norm_num) hs vonMangoldt_sum_isBigO (fun _ ↦ vonMangoldt_nonneg)

/-- Pointwise calculation for the exponential change of variables. -/
theorem exp_substitution_integrand (z : ℂ) (u : ℝ) :
    Real.exp u • ((Chebyshev.psi (Real.exp u) : ℂ) *
      (Real.exp u : ℂ) ^ (-((1 + z) + 1))) =
      ((Real.exp (-u) * Chebyshev.psi (Real.exp u) : ℝ) : ℂ) *
        Complex.exp (-z * (u : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero u)),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
  calc
    _ = (Chebyshev.psi (Real.exp u) : ℂ) *
        (Complex.exp (u : ℂ) * Complex.exp ((u : ℂ) * (-((1 + z) + 1)))) := by ring
    _ = (Chebyshev.psi (Real.exp u) : ℂ) *
        Complex.exp ((u : ℂ) + (u : ℂ) * (-((1 + z) + 1))) := by rw [Complex.exp_add]
    _ = (Chebyshev.psi (Real.exp u) : ℂ) *
        Complex.exp (-(u : ℂ) + -z * (u : ℂ)) := by congr 2; ring
    _ = _ := by rw [Complex.exp_add]; ring

/-- Summation by parts followed by `x = exp u`. -/
theorem F_one_add_eq_mul_integral_B {z : ℂ} (hz : 0 < z.re) :
    F (1 + z) = (1 + z) *
      ∫ u in Ioi (0 : ℝ), (B u : ℂ) * Complex.exp (-z * (u : ℂ)) := by
  rw [F_eq_mul_integral (by simpa using hz)]
  congr 1
  rw [← Real.exp_zero, ← integral_comp_exp_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [exp_substitution_integrand]
  simp [B, (mem_Ioi.mp hu).le]

/-- Absolute integrability of the normalized summatory Laplace integral. -/
theorem integrableOn_B_mul_exp {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ ↦ (B u : ℂ) * Complex.exp (-z * (u : ℂ))) (Ioi 0) := by
  have he := integrableOn_exp_mul_complex_Ioi (a := -z)
    (by simpa using neg_neg_of_pos hz) 0
  exact he.bdd_mul (Complex.measurable_ofReal.comp measurable_B).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ by
      simpa [abs_of_nonneg (B_nonneg u)] using B_le u)

/-- The full-line Laplace integrand is integrable, not merely assigned a totalized integral. -/
theorem integrable_b_mul_exp {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun u : ℝ ↦ b u * Complex.exp (-z * (u : ℂ))) := by
  have he : IntegrableOn (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ))) (Ici 0) := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    exact integrableOn_exp_mul_complex_Ioi (by simpa using neg_neg_of_pos hz) 0
  have hi := (he.integrable_indicator measurableSet_Ici).bdd_mul
    aestronglyMeasurable_b (Eventually.of_forall norm_b_le)
  convert hi using 1
  ext u
  by_cases hu : 0 ≤ u
  · simp [hu]
  · simp [hu, b_eq_zero_of_neg u (lt_of_not_ge hu)]

/-- The exponential substitution and the elementary step-function transform. -/
theorem integral_b_mul_exp_eq {z : ℂ} (hz : 0 < z.re) :
    (∫ u : ℝ, b u * Complex.exp (-z * (u : ℂ))) =
      F (1 + z) / (1 + z) - 1 / z := by
  have he : IntegrableOn (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ))) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using neg_neg_of_pos hz) 0
  have hexp : (∫ u in Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ))) = 1 / z := by
    simpa using integral_exp_mul_complex_Ioi (a := -z)
      (by simpa using neg_neg_of_pos hz) 0
  have hBint : (∫ u in Ioi (0 : ℝ), (B u : ℂ) * Complex.exp (-z * (u : ℂ))) =
      F (1 + z) / (1 + z) := by
    apply (eq_div_iff (one_add_ne_zero hz.le)).2
    rw [F_one_add_eq_mul_integral_B hz]
    ring
  have hfun : (fun u : ℝ ↦ b u * Complex.exp (-z * (u : ℂ))) =
      (Ici (0 : ℝ)).indicator
        (fun u ↦ ((B u : ℂ) - 1) * Complex.exp (-z * (u : ℂ))) := by
    ext u
    by_cases hu : 0 ≤ u
    · simp [b, hu]
    · simp [b, B, hu]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  simp_rw [sub_mul, one_mul]
  rw [integral_sub (integrableOn_B_mul_exp hz) he, hBint, hexp]

/-- Cancellation of the pole after division by `1 + z`. -/
theorem G_eq_F {z : ℂ} (hz : 0 < z.re) :
    G z = F (1 + z) / (1 + z) - 1 / z := by
  rw [G, R_eq (by simpa using hz)]
  rw [show (1 : ℂ) + z - 1 = z by ring]
  have hz0 := Complex.ne_zero_of_re_pos hz
  have h1z := one_add_ne_zero hz.le
  field_simp
  ring

/-- The prime Laplace identity in the exact whole-real-line form used for smoothing. -/
theorem G_eq_laplace (z : ℂ) (hz : 0 < z.re) :
    G z = ∫ u : ℝ, b u * Complex.exp (-z * (u : ℂ)) := by
  rw [G_eq_F hz, integral_b_mul_exp_eq hz]

end Erdos241.Analytic
