import Submission.Maynard.SixthMoment
import Submission.Maynard.ShiftedFourthConcentration

/-!
# Shifted sixth-moment concentration

A nonnegative shift in Markov's inequality for a sixth power gives a
one-sided tail bound.  The exact formula retains the second through sixth
moments of the centered coordinate.  This result is independent of primes.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal ProbabilityTheory

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.ShiftedSixthConcentration

open Maynard.FourthMoment Maynard.ThirdMoment Maynard.FifthMoment Maynard.SixthMoment

/-- Exact sixth moment after adding a constant to a centered bounded random
variable. -/
theorem integral_shift_sixth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f ∞ μ)
    (hmean : (∫ x, f x ∂μ) = 0) (t : ℝ) :
    (∫ x, (f x + t) ^ 6 ∂μ) =
      (∫ x, f x ^ 6 ∂μ) + 6 * t * (∫ x, f x ^ 5 ∂μ) +
        15 * t ^ 2 * (∫ x, f x ^ 4 ∂μ) +
        20 * t ^ 3 * (∫ x, f x ^ 3 ∂μ) +
        15 * t ^ 4 * (∫ x, f x ^ 2 ∂μ) + t ^ 6 := by
  let F (n : ℕ) : Ω → ℝ := fun x => f x ^ n
  have hI (n : ℕ) : Integrable (F n) μ := (memLp_top_pow hf n).integrable (by simp)
  have hpoly : (fun x => (f x + t) ^ 6) =
      F 6 + (fun x => (6 * t) * F 5 x) + (fun x => (15 * t ^ 2) * F 4 x) +
        (fun x => (20 * t ^ 3) * F 3 x) + (fun x => (15 * t ^ 4) * F 2 x) +
        (fun x => (6 * t ^ 5) * F 1 x) + (fun _ => t ^ 6) := by
    funext x
    simp only [Pi.add_apply]
    dsimp [F]
    ring
  rw [hpoly, integral_add' (((((hI 6).add ((hI 5).const_mul (6 * t))).add
      ((hI 4).const_mul (15 * t ^ 2))).add ((hI 3).const_mul (20 * t ^ 3))).add
      ((hI 2).const_mul (15 * t ^ 4)) |>.add ((hI 1).const_mul (6 * t ^ 5)))
      (integrable_const _),
    integral_add' ((((hI 6).add ((hI 5).const_mul (6 * t))).add
      ((hI 4).const_mul (15 * t ^ 2))).add ((hI 3).const_mul (20 * t ^ 3)) |>.add
      ((hI 2).const_mul (15 * t ^ 4))) ((hI 1).const_mul (6 * t ^ 5)),
    integral_add' (((hI 6).add ((hI 5).const_mul (6 * t))).add
      ((hI 4).const_mul (15 * t ^ 2)) |>.add ((hI 3).const_mul (20 * t ^ 3)))
      ((hI 2).const_mul (15 * t ^ 4)),
    integral_add' (((hI 6).add ((hI 5).const_mul (6 * t))).add
      ((hI 4).const_mul (15 * t ^ 2))) ((hI 3).const_mul (20 * t ^ 3)),
    integral_add' ((hI 6).add ((hI 5).const_mul (6 * t)))
      ((hI 4).const_mul (15 * t ^ 2)),
    integral_add' (hI 6) ((hI 5).const_mul (6 * t))]
  simp_rw [integral_const_mul]
  dsimp only [F]
  simp only [pow_one, integral_const, probReal_univ, smul_eq_mul, one_mul,
    hmean, mul_zero, add_zero]

/-- The exact shifted sixth moment of `n` independent centered copies,
expressed through their moments. -/
noncomputable def shiftedSixthFormula {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ) * (∫ x, f x ^ 6 ∂μ) +
    15 * (n : ℝ) * ((n : ℝ) - 1) *
      (∫ x, f x ^ 4 ∂μ) * (∫ x, f x ^ 2 ∂μ) +
    10 * (n : ℝ) * ((n : ℝ) - 1) * (∫ x, f x ^ 3 ∂μ) ^ 2 +
    15 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
      (∫ x, f x ^ 2 ∂μ) ^ 3 +
    6 * t * ((n : ℝ) * (∫ x, f x ^ 5 ∂μ) +
      10 * (n : ℝ) * ((n : ℝ) - 1) *
        (∫ x, f x ^ 3 ∂μ) * (∫ x, f x ^ 2 ∂μ)) +
    15 * t ^ 2 * ((n : ℝ) * (∫ x, f x ^ 4 ∂μ) +
      3 * (n : ℝ) * ((n : ℝ) - 1) * (∫ x, f x ^ 2 ∂μ) ^ 2) +
    20 * t ^ 3 * ((n : ℝ) * (∫ x, f x ^ 3 ∂μ)) +
    15 * t ^ 4 * ((n : ℝ) * (∫ x, f x ^ 2 ∂μ)) + t ^ 6

/-- One-sided concentration for a shifted sixth power of an independent
centered coordinate sum. -/
theorem product_good_probability_shifted_sixth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f ∞ μ)
    (hmean : (∫ x, f x ∂μ) = 0) (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) (n : ℕ) :
    1 - shiftedSixthFormula μ f n t / (a + t) ^ 6 ≤
      (Measure.pi (fun _ : Fin n => μ)).real
        {x : Fin n → Ω | coordSum f n x ≤ a} := by
  let ν : Measure (Fin n → Ω) := Measure.pi (fun _ => μ)
  let S : (Fin n → Ω) → ℝ := coordSum f n
  let A : Set (Fin n → Ω) := {x | a < S x}
  let D : Set (Fin n → Ω) := {x | (a + t) ^ 6 ≤ (S x + t) ^ 6}
  let M : ℝ := shiftedSixthFormula μ f n t
  have hS : MemLp S ∞ ν := coordSum_memLp_top μ f hf n
  have hshift : MemLp (fun x => S x + t) ∞ ν := hS.add (memLp_const _)
  have hS6 : Integrable (fun x => (S x + t) ^ 6) ν :=
    (memLp_top_pow hshift 6).integrable (by simp)
  have hap : 0 < a + t := by linarith
  have hsub : A ⊆ D := by
    intro x hx
    change a < S x at hx
    change (a + t) ^ 6 ≤ (S x + t) ^ 6
    exact pow_le_pow_left₀ hap.le (by linarith) 6
  have hmeasure : ν.real A ≤ ν.real D := measureReal_mono hsub (measure_ne_top ν D)
  have hmoment : (∫ x, (S x + t) ^ 6 ∂ν) = M := by
    have hm := integral_shift_sixth ν S hS (coordSum_mean_zero μ f hf hmean n) t
    change (∫ x, (S x + t) ^ 6 ∂ν) = _ at hm
    rw [coordSum_sixth μ f hf hmean n, coordSum_fifth μ f hf hmean n,
      coordSum_fourth μ f hf hmean n, coordSum_third μ f hf hmean n,
      coordSum_second μ f hf hmean n] at hm
    dsimp [M, shiftedSixthFormula]
    linarith
  have hmarkov : (a + t) ^ 6 * ν.real D ≤ M := by
    have h := mul_meas_ge_le_integral_of_nonneg
      (μ := ν) (f := fun x => (S x + t) ^ 6)
      (Filter.Eventually.of_forall fun x => by positivity) hS6 ((a + t) ^ 6)
    simpa only [D, hmoment] using h
  have htail : ν.real A ≤ M / (a + t) ^ 6 := by
    apply (le_div_iff₀ (pow_pos hap 6)).2
    have hmul := mul_le_mul_of_nonneg_left hmeasure (pow_nonneg hap.le 6)
    nlinarith
  have hmeas : NullMeasurableSet A ν :=
    nullMeasurableSet_lt aemeasurable_const hS.aemeasurable
  have hcompl := probReal_compl_eq_one_sub₀ (μ := ν) hmeas
  have heq : Aᶜ = {x : Fin n → Ω | coordSum f n x ≤ a} := by
    ext x
    simp [A, S, not_lt]
  rw [heq] at hcompl
  change 1 - M / (a + t) ^ 6 ≤ ν.real {x : Fin n → Ω | coordSum f n x ≤ a}
  rw [hcompl]
  linarith

#print axioms integral_shift_sixth
#print axioms product_good_probability_shifted_sixth

end Maynard.ShiftedSixthConcentration
