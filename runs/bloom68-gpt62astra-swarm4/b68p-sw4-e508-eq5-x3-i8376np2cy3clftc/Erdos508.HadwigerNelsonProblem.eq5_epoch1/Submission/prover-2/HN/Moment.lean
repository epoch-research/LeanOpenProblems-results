import Submission.HN.MomentDual
import Submission.HN.MomentJensen
import Submission.HN.MomentRestriction

/-! # O3: fourth moments force the nonzero Fourier coefficients of the residual law to vanish

The indices stored in the finite sums as `0,…,n` stand for the powers `2,4,…,2(n+1)`.
Rotations are algebraic complex numbers of norm exactly one; the law is a law of
additive `ℝ/ℤ`-valued characters, with measurable evaluations. No individual character
is assumed invariant, and no cancellation is used for varying or constant polynomials. -/
namespace HNFormal
open HNAudit Finset Filter MeasureTheory ComplexConjugate
open scoped BigOperators Topology ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- At *each fixed* algebraic rotation the first moments are all the same coefficient.
The fourth moment is bounded above by the balanced entries, before grid averaging. -/
theorem moment_fixed_unit_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (χ : Ω → A →+ UnitAddCircle) (hm : ∀ a, Measurable (fun w => χ w a))
    (hi : MomentRotationInvariant μ χ) (n : ℕ) (x z : A) (hu : ‖(z:ℂ)‖=1) :
    ((n:ℝ)+1)^4 * ‖momentCoeff μ χ x‖^4 ≤ (2*(n:ℝ)+1) * momentBlocks n
      (fun p q => (momentCoeff μ χ (momentArg x z p q)).re) := by
  let F (j : ℕ) (w : Ω) := dyadicPhase (χ w) (momentSite x z j)
  have h := fourth_moment_integral_bounds μ n F (fun j => measurable_moment_phase χ hm _)
    (fun j w => norm_dyadicPhase ..)
  have hmean (j : ℕ) : (∫ w, F j w ∂μ) = momentCoeff μ χ x := momentCoeff_site μ χ hm hi x z hu j
  have entry (p q : ℕ × ℕ) : (∫ w, F p.1 w * F p.2 w * conj (F q.1 w * F q.2 w) ∂μ) =
      momentCoeff μ χ (momentArg x z p q) := by simp [momentCoeff,momentArg,F]
  have cn : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n+1)
  simpa only [hmean, sum_const, card_range, nsmul_eq_mul, norm_mul,
    Nat.cast_add, Nat.cast_one, cn, mul_pow, entry] using h.1.trans h.2

/-- The grid average can be put inside the finite block sum without moving a rotation
outside its character integral. -/
theorem dyadic_moment_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (χ : Ω → A →+ UnitAddCircle) (hm : ∀ a, Measurable (fun w => χ w a))
    (hi : MomentRotationInvariant μ χ) (n m : ℕ) (x : A) :
    ((n:ℝ)+1)^4 * ‖momentCoeff μ χ x‖^4 ≤ (2*(n:ℝ)+1) * momentBlocks n
      (fun p q => 𝔼 r ∈ range (2^m), (momentCoeff μ χ (momentArg x (momentUnit m r) p q)).re) := by
  calc _ ≤ 𝔼 r ∈ range (2^m), (2*(n:ℝ)+1) * momentBlocks n
        (fun p q => (momentCoeff μ χ (momentArg x (momentUnit m r) p q)).re) :=
         le_expect (nonempty_range_iff.mpr (by positivity)) (fun r hr =>
           moment_fixed_unit_bound μ χ hm hi n x _ (momentUnit_spec (mem_range.mp hr)).1)
       _ = _ := by simp only [← mul_expect, momentBlocks, expect_sum_comm]

/-- Exact surviving multiplicity bound for `N = n+1` positive indices:
`N⁴ |c(x)|⁴ ≤ (2N-1)(2N²-N)`. -/
theorem zeroBranch_fourth_moment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (χ : Ω → A →+ UnitAddCircle) (hm : ∀ a, Measurable (fun w => χ w a))
    (hi : MomentRotationInvariant μ χ) (hz : ∀ᵐ w ∂μ, dyadicLiftSubgroup (χ w) = ⊥)
    {x : A} (hx : x ≠ 0) (n : ℕ) :
    ((n:ℝ)+1)^4 * ‖momentCoeff μ χ x‖^4 ≤ (2*(n:ℝ)+1) * (2*((n:ℝ)+1)^2-((n:ℝ)+1)) := by
  let B (m : ℕ) (p q : ℕ × ℕ) := 𝔼 r ∈ range (2^m), (momentCoeff μ χ (momentArg x (momentUnit m r) p q)).re
  let δ (p q : ℕ × ℕ) : ℝ := if q=p ∨ q=p.swap then 1 else 0
  have entry (s : ℕ) (p : ℕ × ℕ) (hp : p ∈ momentPairs n s) (q : ℕ × ℕ) (hq : q ∈ momentPairs n s) :
      Tendsto (fun m => B m p q) atTop (𝓝 (δ p q)) := by
    have he := (mem_momentPairs.mp hp).2.trans (mem_momentPairs.mp hq).2.symm
    have e := moment_entry_tendsto μ χ hm hi hz hx he
    have er := Complex.continuous_re.continuousAt.tendsto.comp e
    simpa only [Function.comp_def, Complex.re_expect, apply_ite Complex.re, Complex.one_re,
      Complex.zero_re, B,δ] using er
  have total : Tendsto (fun m => momentBlocks n (B m)) atTop (𝓝 (momentBlocks n δ)) :=
    tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun p hp => tendsto_finsetSum _ fun q hq => entry s p hp q hq
  change Tendsto _ _ (𝓝 (momentBlocks n (fun p q => if q=p ∨ q=p.swap then (1:ℝ) else 0))) at total
  rw [momentBlocks_diagonal] at total
  exact ge_of_tendsto' (total.const_mul _) (fun m => dyadic_moment_bound μ χ hm hi n m x)

/-- Quantitative simplification of the exact fourth moment bound. -/
theorem zeroBranch_fourth_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (χ : Ω → A →+ UnitAddCircle) (hm : ∀ a, Measurable (fun w => χ w a))
    (hi : MomentRotationInvariant μ χ) (hz : ∀ᵐ w ∂μ, dyadicLiftSubgroup (χ w) = ⊥)
    {x : A} (hx : x ≠ 0) (n : ℕ) : ‖momentCoeff μ χ x‖^4 ≤ 4/((n:ℝ)+1) := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  apply (le_div_iff₀ hn).mpr
  apply le_of_mul_le_mul_right _ (pow_pos hn 3)
  calc ‖momentCoeff μ χ x‖^4 * ((n:ℝ)+1) * (((n:ℝ)+1)^3) = ((n:ℝ)+1)^4 * ‖momentCoeff μ χ x‖^4 := by ring
       _ ≤ _ := zeroBranch_fourth_moment μ χ hm hi hz hx n
       _ ≤ _ := by nlinarith [sq_nonneg (n:ℝ)]

/-- **O3 (probability version).** Every nonzero Fourier coefficient of the invariant
zero-lift-branch law vanishes. The only branch hypothesis is the actual a.e. zero subgroup. -/
theorem zeroBranch_fourier_eq_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    (χ : Ω → A →+ UnitAddCircle) (hm : ∀ a, Measurable (fun w => χ w a))
    (hi : MomentRotationInvariant μ χ) (hz : ∀ᵐ w ∂μ, dyadicLiftSubgroup (χ w) = ⊥)
    {x : A} (hx : x ≠ 0) : momentCoeff μ χ x = 0 := by
  have lim : Tendsto (fun n : ℕ => 4/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc, mul_one, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 4
  have h := ge_of_tendsto' lim (zeroBranch_fourth_le μ χ hm hi hz hx)
  by_contra hn
  exact (not_lt_of_ge h) (pow_pos (norm_pos_iff.mpr hn) 4)

/-- O3 without normalization, including the measure of total mass zero. -/
theorem zeroBranch_fourier_eq_zero_finite (μ : Measure Ω) [IsFiniteMeasure μ]
    (χ : Ω → A →+ UnitAddCircle) (hm : ∀ a, Measurable (fun w => χ w a))
    (hi : MomentRotationInvariant μ χ) (hz : ∀ᵐ w ∂μ, dyadicLiftSubgroup (χ w) = ⊥)
    {x : A} (hx : x ≠ 0) : momentCoeff μ χ x = 0 := by
  by_cases h : μ = 0
  · simp [h, momentCoeff]
  let : NeZero μ := ⟨h⟩
  let c := (μ Set.univ)⁻¹
  have hi' : MomentRotationInvariant (c • μ) χ := by
    intro u hu; simp only [Measure.map_smul, hi u hu]
  have he := zeroBranch_fourier_eq_zero (c • μ) χ hm hi' (Measure.ae_smul_measure hz c) hx
  rw [momentCoeff, integral_smul_measure, smul_eq_zero] at he
  exact he.resolve_left (ENNReal.toReal_ne_zero.mpr
    ⟨ENNReal.inv_ne_zero.mpr (measure_ne_top _ _), ENNReal.inv_ne_top.mpr (Measure.measure_univ_ne_zero.mpr h)⟩)

/-- **O3 on the original finite law.** Without a probability or support hypothesis on
`μ`, restricting it to its actual zero branch kills every nonzero coefficient. -/
theorem residual_fourier_eq_zero (μ : Measure Ω) [IsFiniteMeasure μ]
    (χ : Ω → A →+ UnitAddCircle) (hm : ∀ a, Measurable (fun w => χ w a))
    (hi : MomentRotationInvariant μ χ) {x : A} (hx : x ≠ 0) :
    (∫ w in {w | dyadicLiftSubgroup (χ w) = ⊥}, (AddCircle.toCircle (χ w x) : ℂ) ∂μ) = 0 :=
  zeroBranch_fourier_eq_zero_finite (μ.restrict (momentZeroBranch χ)) χ hm (hi.restrict_zeroBranch hm)
    (ae_restrict_mem (measurableSet_momentZeroBranch χ hm)) hx

/-- Useful orthogonality form: a residual pair coefficient is *exactly* the unnormalized
branch mass on the diagonal, and zero off the diagonal. -/
theorem residual_pair_correlation (μ : Measure Ω) [IsFiniteMeasure μ]
    (χ : Ω → A →+ UnitAddCircle) (hm : ∀ a, Measurable (fun w => χ w a))
    (hi : MomentRotationInvariant μ χ) (x y : A) :
    (∫ w in momentZeroBranch χ, dyadicPhase (χ w) x * conj (dyadicPhase (χ w) y) ∂μ) =
      if x=y then (μ.real (momentZeroBranch χ) : ℂ) else 0 := by
  simp only [← dyadicPhase_sub]
  split_ifs with he
  · simp [he,dyadicPhase, Complex.real_smul]
  · exact residual_fourier_eq_zero μ χ hm hi (sub_ne_zero.mpr he)

/-- **O3, concrete dual version.** Start with a finite measure directly on the dual
and invariance under its usual rotations. No measurability, restriction invariance,
positive residual mass, or cancellation hypotheses have to be supplied. -/
theorem MomentDual.residual_fourier_eq_zero (μ : Measure MomentDual) [IsFiniteMeasure μ]
    (hi : ∀ u : A, ‖(u:ℂ)‖=1 → Measure.map (MomentDual.rotate u) μ = μ) {x : A} (hx : x ≠ 0) :
    (∫ f in {f : MomentDual | dyadicLiftSubgroup f.toCharacter = ⊥},
      (AddCircle.toCircle (f.val x) : ℂ) ∂μ) = 0 :=
  HNFormal.residual_fourier_eq_zero μ MomentDual.toCharacter MomentDual.measurable_eval
    (MomentDual.rotationInvariant hi) hx

end
end HNFormal
