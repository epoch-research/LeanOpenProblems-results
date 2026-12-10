import Submission.E101.Stationary.StableAverage

/-!
# Uniform finite-window orbit laws

Choose an **origin** uniformly in `W` and read `shift g x`. Distinct origins
which give the same state still contribute separately. There is no action on
measures, stationarity, freeness or topology required to define `orbitLaw`.
-/

namespace E101.Process

open MeasureTheory Filter Topology
open scoped ENNReal Pointwise symmDiff

variable {G X : Type*} [MeasurableSpace X]

/-- The law of a uniform translate of a fixed state. -/
noncomputable def orbitLaw (shift : G → X → X) (W : Finset G) (hW : W.Nonempty) (x : X) :
    ProbabilityMeasure X :=
  ⟨Stationary.finsetLawAverage W (fun g ↦ Measure.dirac (shift g x)), ⟨by
    simp only [Stationary.finsetLawAverage, Measure.smul_apply, Measure.finsetSum_apply, measure_univ,
      Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hW.card_pos.ne') (by finiteness)⟩⟩

section Evaluation
variable [MeasurableSingletonClass X] (shift : G → X → X) (W : Finset G) (hW : W.Nonempty) (x : X)

/-- Every real observation is integrable under the finite empirical law. -/
theorem integrable_orbitLaw (f : X → ℝ) : Integrable f (orbitLaw shift W hW x : Measure X) := by
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast hW.card_pos.ne'))
  exact integrable_finsetSum_measure.mpr fun g _ ↦ integrable_dirac (by finiteness)

theorem integral_orbitLaw (f : X → ℝ) :
    ∫ z, f z ∂(orbitLaw shift W hW x : Measure X) = (∑ g ∈ W, f (shift g x)) / W.card := by
  rw [orbitLaw, ProbabilityMeasure.coe_mk, Stationary.integral_finsetLawAverage, div_eq_inv_mul]
  · simp only [integral_dirac]
  · exact fun _ _ ↦ integrable_dirac (by finiteness)

theorem lintegral_orbitLaw (f : X → ℝ≥0∞) :
    ∫⁻ z, f z ∂(orbitLaw shift W hW x : Measure X) = (∑ g ∈ W, f (shift g x)) / W.card := by
  simp only [orbitLaw, ProbabilityMeasure.coe_mk, Stationary.finsetLawAverage, lintegral_smul_measure,
    lintegral_finsetSum_measure, lintegral_dirac, smul_eq_mul, ENNReal.div_eq_inv_mul]

open scoped Classical in
/-- Event probabilities count origins, not distinct states in the event. -/
theorem orbitLaw_apply (A : Set X) : (orbitLaw shift W hW x : Measure X) A =
    ((W.filter (fun g ↦ shift g x ∈ A)).card : ℝ≥0∞) / W.card := by
  simp only [orbitLaw, ProbabilityMeasure.coe_mk, Stationary.finsetLawAverage, Measure.smul_apply,
    Measure.finsetSum_apply, Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, Finset.sum_boole,
    smul_eq_mul, ENNReal.div_eq_inv_mul]

open scoped Classical in
theorem orbitLaw_apply_eq_zero {A : Set X} (hA : ∀ g ∈ W, shift g x ∉ A) :
    (orbitLaw shift W hW x : Measure X) A = 0 := by
  rw [orbitLaw_apply, Finset.filter_false_of_mem hA]
  simp

end Evaluation

variable [AddGroup G] [DecidableEq G]

/-- Counting-measure Følner hypothesis in the same units as the finite-sum defect. -/
def VanishingBoundary (W : ℕ → Finset G) : Prop :=
  ∀ g : G, Tendsto (fun n ↦ (((g +ᵥ W n) ∆ W n).card : ℝ) / (W n).card) atTop (𝓝 0)

/-- Rerooting an observation costs at most boundary/volume times its sup bound.
Only the composition law of the action is needed. -/
theorem norm_integral_shift_sub_le [MeasurableSingletonClass X] (shift : G → X → X)
    (hadd : ∀ g k z, shift (g + k) z = shift g (shift k z))
    (W : Finset G) (hW : W.Nonempty) (x : X) (g : G) (f : X → ℝ) {M : ℝ} (hf : ∀ z, ‖f z‖ ≤ M) :
    ‖(∫ z, f (shift g z) ∂(orbitLaw shift W hW x : Measure X)) -
      ∫ z, f z ∂(orbitLaw shift W hW x : Measure X)‖ ≤ (((g +ᵥ W) ∆ W).card / (W.card : ℝ)) * M := by
  let w k := f (shift k x)
  have hreindex : ∑ k ∈ W, f (shift g (shift k x)) = ∑ k ∈ g +ᵥ W, w k := by
    simp only [Finset.vadd_finset_def, vadd_eq_add, Finset.sum_image (add_right_injective g).injOn,
      w, hadd]
  rw [integral_orbitLaw, integral_orbitLaw, hreindex, ← sub_div, norm_div,
    Real.norm_natCast, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (Stationary.norm_sub_sum_le_symmDiff (g +ᵥ W) W w
    (fun k ↦ hf (shift k x))) (Nat.cast_nonneg _)

end E101.Process
