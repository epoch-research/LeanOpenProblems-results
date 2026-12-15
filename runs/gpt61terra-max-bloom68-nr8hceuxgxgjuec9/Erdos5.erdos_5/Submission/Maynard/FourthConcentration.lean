import Submission.Maynard.FourthMoment

/-!
# Fourth-moment product concentration

For independent copies of an essentially bounded centered real random
variable, Markov's inequality applied to the fourth power gives an explicit
lower bound on the probability that their sum lies below a positive
threshold.  The fourth-moment identity is proved in `FourthMoment`.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal ProbabilityTheory

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.FourthConcentration

open Maynard.FourthMoment

/-- A one-sided fourth-moment bound for independent centered coordinates. -/
theorem product_good_probability_of_fourth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f ∞ μ)
    (hmean : (∫ x, f x ∂μ) = 0) (a : ℝ) (ha : 0 < a) (n : ℕ) :
    1 - ((n : ℝ) * (∫ x, f x ^ 4 ∂μ) +
      3 * (n : ℝ) * ((n : ℝ) - 1) * (∫ x, f x ^ 2 ∂μ) ^ 2) / a ^ 4 ≤
        (Measure.pi (fun _ : Fin n => μ)).real
          {x : Fin n → Ω | coordSum f n x ≤ a} := by
  let ν : Measure (Fin n → Ω) := Measure.pi (fun _ => μ)
  let S : (Fin n → Ω) → ℝ := coordSum f n
  let A : Set (Fin n → Ω) := {x | a < S x}
  let D : Set (Fin n → Ω) := {x | a ^ 4 ≤ S x ^ 4}
  have hS : MemLp S ∞ ν := coordSum_memLp_top μ f hf n
  have hS4 : Integrable (fun x => S x ^ 4) ν :=
    (memLp_top_pow hS 4).integrable (by simp)
  have hsub : A ⊆ D := by
    intro x hx
    change a < S x at hx
    change a ^ 4 ≤ S x ^ 4
    exact pow_le_pow_left₀ ha.le hx.le 4
  have hmeasure : ν.real A ≤ ν.real D := measureReal_mono hsub (measure_ne_top ν D)
  have hmarkov : a ^ 4 * ν.real D ≤ ∫ x, S x ^ 4 ∂ν := by
    have h := mul_meas_ge_le_integral_of_nonneg
      (μ := ν) (f := fun x => S x ^ 4)
      (Filter.Eventually.of_forall fun x => by positivity) hS4 (a ^ 4)
    simpa only [D] using h
  have htail : ν.real A ≤
      ((n : ℝ) * (∫ x, f x ^ 4 ∂μ) +
        3 * (n : ℝ) * ((n : ℝ) - 1) * (∫ x, f x ^ 2 ∂μ) ^ 2) / a ^ 4 := by
    apply (le_div_iff₀ (pow_pos ha 4)).2
    have hmul := mul_le_mul_of_nonneg_left hmeasure (pow_nonneg ha.le 4)
    have hm := coordSum_fourth μ f hf hmean n
    change (∫ x, S x ^ 4 ∂ν) = _ at hm
    rw [hm] at hmarkov
    nlinarith
  have hmeas : NullMeasurableSet A ν :=
    nullMeasurableSet_lt aemeasurable_const hS.aemeasurable
  have hcompl := probReal_compl_eq_one_sub₀ (μ := ν) hmeas
  have heq : Aᶜ = {x : Fin n → Ω | coordSum f n x ≤ a} := by
    ext x
    simp [A, S, not_lt]
  rw [heq] at hcompl
  change 1 - ((n : ℝ) * (∫ x, f x ^ 4 ∂μ) +
    3 * (n : ℝ) * ((n : ℝ) - 1) * (∫ x, f x ^ 2 ∂μ) ^ 2) / a ^ 4 ≤
      ν.real {x : Fin n → Ω | coordSum f n x ≤ a}
  rw [hcompl]
  linarith

#print axioms product_good_probability_of_fourth

end Maynard.FourthConcentration
