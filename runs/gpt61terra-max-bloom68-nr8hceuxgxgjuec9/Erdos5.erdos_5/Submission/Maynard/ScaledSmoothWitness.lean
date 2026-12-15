import Submission.Maynard.ScaledSimplex
import Submission.Maynard.FunctionalContinuity

/-!
# Smoothing the independently scaled 767-dimensional witness

The profile is smoothed at the seven step faces and at the unit-simplex
face.  Away from finitely many affine hyperplanes, the approximants agree
with the step profile eventually.  The generic mass/slice dominated-
convergence theorem then preserves the strict certified margin.
-/

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators ENNReal BoundedContinuousFunction

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.ScaledSmoothWitness

open Maynard.VariationalStep Maynard.SimplexTest Maynard.SimplexScale
open Maynard.PiecewiseTest Maynard.SmoothProfile Maynard.ScaledSimplex
open Maynard.FunctionalContinuity

/-- Smooth profile with a cutoff parameter independent of the dimension. -/
noncomputable def smoothF (n k : ℕ) (T : ℝ) (x : Fin k → ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * (1 - ∑ i, x i)) *
    ∏ i, smoothG n (T * x i)

theorem smoothF_contDiff (n k : ℕ) (T : ℝ) (r : ℕ∞) :
    ContDiff ℝ r (smoothF n k T) := by
  unfold smoothF
  apply ContDiff.mul
  · apply Real.smoothTransition.contDiff.comp
    have hs : ContDiff ℝ r (fun x : Fin k → ℝ => ∑ i, x i) := by
      exact ContDiff.sum (fun i hi => by fun_prop)
    exact contDiff_const.mul (contDiff_const.sub hs)
  · apply contDiff_prod
    intro i hi
    apply (smoothG_contDiff n r).comp
    fun_prop

theorem smoothF_bounds (n k : ℕ) (T : ℝ) (x : Fin k → ℝ) :
    0 ≤ smoothF n k T x ∧ smoothF n k T x ≤ 1 := by
  have hp0 : 0 ≤ ∏ i : Fin k, smoothG n (T * x i) :=
    Finset.prod_nonneg (fun i hi => (smoothG_bounds n _).1)
  have hp : (∏ i : Fin k, smoothG n (T * x i)) ≤ 1 :=
    Finset.prod_le_one (fun i hi => (smoothG_bounds n _).1)
      (fun i hi => smoothG_le_one n _)
  unfold smoothF
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) hp0
  · exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) hp0).trans (by simpa using hp)

/-- Every approximant is supported in the unit simplex for positive cutoff. -/
theorem support_smoothF_subset_simplex {k : ℕ} {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Function.support (smoothF n k T) ⊆ simplex k := by
  classical
  intro x hx
  have hne : smoothF n k T x ≠ 0 := Function.mem_support.mp hx
  have hcut : Real.smoothTransition (((n : ℝ) + 1) * (1 - ∑ i, x i)) ≠ 0 := by
    intro hz
    apply hne
    simp [smoothF, hz]
  have hsum : (∑ i, x i) ≤ 1 := by
    by_contra hn
    have hn' : 1 < ∑ i, x i := lt_of_not_ge hn
    apply hcut
    apply Real.smoothTransition.zero_of_nonpos
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hcoord (i : Fin k) : 0 ≤ x i := by
    by_contra hn
    have hn' : x i ≤ 0 := le_of_not_ge hn
    have hz : smoothG n (T * x i) = 0 :=
      smoothG_zero_of_nonpos n (mul_nonpos_of_nonneg_of_nonpos hT.le hn')
    have hp : (∏ j : Fin k, smoothG n (T * x j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    exact hne (by simp [smoothF, hp])
  exact ⟨hcoord, hsum⟩

/-- Points off the simplex face and the finitely many rescaled step faces. -/
def Regular (k : ℕ) (T : ℝ) (x : Fin k → ℝ) : Prop :=
  (∑ i, x i) ≠ 1 ∧
    ∀ i : Fin k, ∀ j : Fin 7, T * x i ≠ lower j ∧ T * x i ≠ upper j

/-- The regular set has full finite-dimensional Lebesgue measure. -/
theorem ae_regular (k : ℕ) {T : ℝ} (hT : T ≠ 0) :
    ∀ᵐ x : Fin k → ℝ, Regular k T x := by
  have hsum : ∀ᵐ x : Fin k → ℝ, (∑ i, x i) ≠ 1 := by
    apply ae_iff.mpr
    simpa only [not_not] using sum_plane_null k
  have hcoord (i : Fin k) (a : ℝ) :
      ∀ᵐ x : Fin k → ℝ, T * x i ≠ a := by
    have hbase : ∀ᵐ x : Fin k → ℝ, x i ≠ a / T := by
      apply ae_iff.mpr
      simpa only [not_not] using coordinate_plane_null k i (a / T)
    filter_upwards [hbase] with x hx heq
    apply hx
    apply (eq_div_iff hT).2
    simpa only [mul_comm] using heq
  have hcoords : ∀ᵐ x : Fin k → ℝ, ∀ i : Fin k, ∀ j : Fin 7,
      T * x i ≠ lower j ∧ T * x i ≠ upper j := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    exact (hcoord i (lower j)).and (hcoord i (upper j))
  filter_upwards [hsum, hcoords] with x h₁ h₂
  exact ⟨h₁, h₂⟩

/-- At every regular point, the smooth approximants eventually agree exactly
with the independently scaled step profile. -/
theorem eventually_smoothF_eq_F {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Fin k → ℝ} (hx : Regular k T x) :
    ∀ᶠ n : ℕ in atTop, smoothF n k T x = Maynard.ScaledSimplex.F k T x := by
  classical
  have hg : ∀ᶠ n : ℕ in atTop, ∀ i : Fin k,
      smoothG n (T * x i) = g (T * x i) := by
    apply Filter.eventually_all.mpr
    intro i
    apply eventually_smoothG_eq_g
    · intro j; exact (hx.2 i j).1
    · intro j; exact (hx.2 i j).2
  have hscaled : (∑ i : Fin k, (T • x) i) = T * ∑ i, x i := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rcases lt_or_gt_of_ne hx.1 with hs | hs
  · have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (1 - ∑ i, x i)) atTop atTop :=
      (tendsto_mul_const_atTop_of_pos (sub_pos.mpr hs)).2 htop
    have hcond : (∑ i : Fin k, (T • x) i) ≤ T := by
      rw [hscaled]
      nlinarith
    have hcond' : (∑ i : Fin k, T * x i) ≤ T := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hcond
    filter_upwards [hg, (tendsto_atTop.1 ht) 1] with n hn hn'
    simp only [smoothF, Maynard.ScaledSimplex.F, Maynard.ScaledStep.test,
      Pi.smul_apply, smul_eq_mul, hcond', if_true,
      Real.smoothTransition.one_of_one_le hn', one_mul]
    exact Finset.prod_congr rfl (fun i hi => hn i)
  · have hcond : ¬ (∑ i : Fin k, (T • x) i) ≤ T := by
      rw [hscaled]
      nlinarith
    have hcond' : ¬ (∑ i : Fin k, T * x i) ≤ T := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hcond
    filter_upwards [] with n
    have hz : Real.smoothTransition (((n : ℝ) + 1) * (1 - ∑ i, x i)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    simp only [smoothF, Maynard.ScaledSimplex.F, Maynard.ScaledStep.test,
      Pi.smul_apply, smul_eq_mul, hcond', if_false, hz, zero_mul]

theorem ae_tendsto_smoothF {k : ℕ} {T : ℝ} (hT : 0 < T) :
    ∀ᵐ x : Fin k → ℝ, Tendsto (fun n : ℕ => smoothF n k T x) atTop
      (𝓝 (Maynard.ScaledSimplex.F k T x)) := by
  filter_upwards [ae_regular k hT.ne'] with x hx
  have heq : (fun n : ℕ => smoothF n k T x) =ᶠ[atTop]
      (fun _ => Maynard.ScaledSimplex.F k T x) := eventually_smoothF_eq_F hT hx
  exact Tendsto.congr' heq.symm tendsto_const_nhds

/-- Smoothing preserves the strict 767-dimensional detector margin. -/
theorem eventually_smooth_detector_margin :
    ∀ᶠ n : ℕ in atTop,
      unitMass 767 (smoothF n 767 848) < ((1 / 4 : ℝ) - 1 / 50000) *
        ∑ i : Fin 767, unitSliceJ 766 (smoothF n 767 848) i := by
  have hcont (n : ℕ) : Continuous (smoothF n 767 848) :=
    (smoothF_contDiff n 767 848 0).continuous
  have hb (n : ℕ) (x : Fin 767 → ℝ) := smoothF_bounds n 767 848 x
  have hae := ae_tendsto_smoothF (k := 767) (T := 848) (by norm_num)
  have hm := tendsto_unitMass (fun n => smoothF n 767 848)
    (Maynard.ScaledSimplex.F 767 848) hcont hb hae
  have hs : Tendsto (fun n : ℕ => ∑ i : Fin 767, unitSliceJ 766 (smoothF n 767 848) i)
      atTop (𝓝 (∑ i : Fin 767, unitSliceJ 766 (Maynard.ScaledSimplex.F 767 848) i)) := by
    exact tendsto_finsetSum Finset.univ (fun i hi =>
      tendsto_unitSliceJ i (fun n => smoothF n 767 848)
        (Maynard.ScaledSimplex.F 767 848) hcont hb hae)
  exact hm.eventually_lt (hs.const_mul ((1 / 4 : ℝ) - 1 / 50000))
    Maynard.ScaledSimplex.step_detector_margin

/-- Every score strictly below the certified step score is eventually
attained by the smooth approximants, whose masses are strictly positive. -/
theorem eventually_smooth_score_gt {a : ℝ} (ha : a < 3365980267 / 841375000) :
    ∀ᶠ n : ℕ in atTop,
      0 < unitMass 767 (smoothF n 767 848) ∧
      a < (∑ i : Fin 767, unitSliceJ 766 (smoothF n 767 848) i) /
        unitMass 767 (smoothF n 767 848) := by
  have hcont (n : ℕ) : Continuous (smoothF n 767 848) :=
    (smoothF_contDiff n 767 848 0).continuous
  have hb (n : ℕ) (x : Fin 767 → ℝ) := smoothF_bounds n 767 848 x
  have hae := ae_tendsto_smoothF (k := 767) (T := 848) (by norm_num)
  have hm := tendsto_unitMass (fun n => smoothF n 767 848)
    (Maynard.ScaledSimplex.F 767 848) hcont hb hae
  have hs : Tendsto (fun n : ℕ => ∑ i : Fin 767, unitSliceJ 766 (smoothF n 767 848) i)
      atTop (𝓝 (∑ i : Fin 767, unitSliceJ 766 (Maynard.ScaledSimplex.F 767 848) i)) := by
    exact tendsto_finsetSum Finset.univ (fun i hi =>
      tendsto_unitSliceJ i (fun n => smoothF n 767 848)
        (Maynard.ScaledSimplex.F 767 848) hcont hb hae)
  have hmass := hm.eventually_const_lt Maynard.ScaledSimplex.step_mass_pos
  have hstep : a * unitMass 767 (Maynard.ScaledSimplex.F 767 848) <
      ∑ i : Fin 767, unitSliceJ 766 (Maynard.ScaledSimplex.F 767 848) i :=
    (lt_div_iff₀ Maynard.ScaledSimplex.step_mass_pos).mp
      (ha.trans_le Maynard.ScaledSimplex.step_score_lower)
  have hmargin := (hm.const_mul a).eventually_lt hs hstep
  filter_upwards [hmass, hmargin] with n hmass' hmargin'
  exact ⟨hmass', (lt_div_iff₀ hmass').mpr hmargin'⟩

/-- Every smaller score is achieved by a globally smooth compactly supported
unit-simplex test. -/
theorem exists_smooth_unit_simplex_score {a : ℝ} (ha : a < 3365980267 / 841375000) :
    ∃ f : (Fin 767 → ℝ) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ simplex 767 ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      0 < unitMass 767 f ∧
      a < (∑ i : Fin 767, unitSliceJ 766 f i) / unitMass 767 f := by
  obtain ⟨n, hn⟩ := (eventually_smooth_score_gt ha).exists
  have hsupp : tsupport (smoothF n 767 848) ⊆ simplex 767 :=
    closure_minimal (support_smoothF_subset_simplex (by norm_num) n)
      (Maynard.SmoothWitness.closed_simplex 767)
  have hcompact : HasCompactSupport (smoothF n 767 848) := by
    change IsCompact (tsupport (smoothF n 767 848))
    exact (Maynard.SmoothIntegration.compact_cube 767).of_isClosed_subset
      (isClosed_tsupport _) (hsupp.trans (simplex_subset_cube 767))
  exact ⟨smoothF n 767 848, smoothF_contDiff n 767 848 (⊤ : ℕ∞), hcompact,
    hsupp, smoothF_bounds n 767 848, hn.1, hn.2⟩

/-- A bounded continuous unit-simplex witness for the unconditional
767-dimensional Maynard detector. -/
theorem exists_detector_witness :
    ∃ F : (Fin 767 → ℝ) →ᵇ ℝ,
      (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
      Function.support F ⊆ simplex 767 ∧
      unitMass 767 F < ((1 / 4 : ℝ) - 1 / 50000) *
        ∑ i : Fin 767, unitSliceJ 766 F i := by
  obtain ⟨n, hn⟩ := eventually_smooth_detector_margin.exists
  let f := smoothF n 767 848
  have hnorm : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (smoothF_bounds n 767 848 x).1]
    exact (smoothF_bounds n 767 848 x).2
  let G : (Fin 767 → ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f
      (smoothF_contDiff n 767 848 (⊤ : ℕ∞)).continuous 1 hnorm
  have hcoe : (⇑G : (Fin 767 → ℝ) → ℝ) = f := rfl
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x
    rw [hcoe]
    exact smoothF_bounds n 767 848 x
  · rw [hcoe]
    exact support_smoothF_subset_simplex (by norm_num) n
  · simpa only [hcoe] using hn

#print axioms ae_regular
#print axioms eventually_smoothF_eq_F
#print axioms ae_tendsto_smoothF
#print axioms eventually_smooth_detector_margin
#print axioms eventually_smooth_score_gt
#print axioms exists_smooth_unit_simplex_score
#print axioms exists_detector_witness

end Maynard.ScaledSmoothWitness
