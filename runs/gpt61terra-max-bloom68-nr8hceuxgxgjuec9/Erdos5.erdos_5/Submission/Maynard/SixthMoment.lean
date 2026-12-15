import Submission.Maynard.FifthMoment

/-!
# Sixth moments of independent centered coordinates

The exact sixth moment of a finite sum of independent centered bounded
coordinates follows by adding one coordinate at a time.  This analytic
identity is independent of the prime-gap application.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal ProbabilityTheory

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.SixthMoment

open Maynard.FourthMoment Maynard.ThirdMoment Maynard.FifthMoment

/-- Sixth moment of a sum on a product space after both means vanish. -/
theorem integral_add_sixth {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω → ℝ) (g : Ξ → ℝ) (hf : MemLp f ∞ μ) (hg : MemLp g ∞ ν)
    (hfm : (∫ x, f x ∂μ) = 0) (hgm : (∫ x, g x ∂ν) = 0) :
    (∫ z : Ω × Ξ, (f z.1 + g z.2) ^ 6 ∂(μ.prod ν)) =
      (∫ x, f x ^ 6 ∂μ) +
        15 * (∫ x, f x ^ 4 ∂μ) * (∫ x, g x ^ 2 ∂ν) +
        20 * (∫ x, f x ^ 3 ∂μ) * (∫ x, g x ^ 3 ∂ν) +
        15 * (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 4 ∂ν) +
        (∫ x, g x ^ 6 ∂ν) := by
  have hfI (a : ℕ) : Integrable (fun x => f x ^ a) μ :=
    (memLp_top_pow hf a).integrable (by simp)
  have hgI (b : ℕ) : Integrable (fun x => g x ^ b) ν :=
    (memLp_top_pow hg b).integrable (by simp)
  let F (a b : ℕ) : Ω × Ξ → ℝ := fun z => f z.1 ^ a * g z.2 ^ b
  have hI (a b : ℕ) : Integrable (F a b) (μ.prod ν) := (hfI a).mul_prod (hgI b)
  have hpoly : (fun z : Ω × Ξ => (f z.1 + g z.2) ^ 6) =
      F 6 0 + (fun z => 6 * F 5 1 z) + (fun z => 15 * F 4 2 z) +
        (fun z => 20 * F 3 3 z) + (fun z => 15 * F 2 4 z) +
        (fun z => 6 * F 1 5 z) + F 0 6 := by
    funext z
    simp only [Pi.add_apply]
    dsimp [F]
    ring
  rw [hpoly, integral_add' (((((hI 6 0).add ((hI 5 1).const_mul 6)).add
      ((hI 4 2).const_mul 15)).add ((hI 3 3).const_mul 20)).add
      ((hI 2 4).const_mul 15) |>.add ((hI 1 5).const_mul 6)) (hI 0 6),
    integral_add' ((((hI 6 0).add ((hI 5 1).const_mul 6)).add
      ((hI 4 2).const_mul 15)).add ((hI 3 3).const_mul 20) |>.add
      ((hI 2 4).const_mul 15)) ((hI 1 5).const_mul 6),
    integral_add' (((hI 6 0).add ((hI 5 1).const_mul 6)).add
      ((hI 4 2).const_mul 15) |>.add ((hI 3 3).const_mul 20)) ((hI 2 4).const_mul 15),
    integral_add' (((hI 6 0).add ((hI 5 1).const_mul 6)).add
      ((hI 4 2).const_mul 15)) ((hI 3 3).const_mul 20),
    integral_add' ((hI 6 0).add ((hI 5 1).const_mul 6)) ((hI 4 2).const_mul 15),
    integral_add' (hI 6 0) ((hI 5 1).const_mul 6)]
  simp_rw [integral_const_mul]
  dsimp only [F]
  have hprod (a b : ℕ) :
      (∫ z : Ω × Ξ, f z.1 ^ a * g z.2 ^ b ∂(μ.prod ν)) =
        (∫ x, f x ^ a ∂μ) * (∫ x, g x ^ b ∂ν) :=
    integral_prod_mul (fun x => f x ^ a) (fun x => g x ^ b)
  rw [hprod 6 0, hprod 5 1, hprod 4 2, hprod 3 3, hprod 2 4,
    hprod 1 5, hprod 0 6]
  simp only [pow_zero, pow_one, integral_const, probReal_univ, smul_eq_mul,
    one_mul, mul_one, hfm, hgm, mul_zero, zero_mul, add_zero]
  ring

/-- Adding one independent coordinate gives the sixth-moment recurrence. -/
theorem coordSum_sixth_succ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f ∞ μ)
    (hmean : (∫ x, f x ∂μ) = 0) (n : ℕ) :
    (∫ x, (coordSum f (n + 1) x) ^ 6 ∂(Measure.pi (fun _ : Fin (n + 1) => μ))) =
      (∫ x, f x ^ 6 ∂μ) +
        30 * (n : ℝ) * (∫ x, f x ^ 4 ∂μ) * (∫ x, f x ^ 2 ∂μ) +
        20 * (n : ℝ) * (∫ x, f x ^ 3 ∂μ) ^ 2 +
        45 * (n : ℝ) * ((n : ℝ) - 1) * (∫ x, f x ^ 2 ∂μ) ^ 3 +
        (∫ x, (coordSum f n x) ^ 6 ∂(Measure.pi (fun _ : Fin n => μ))) := by
  let ν : Measure (Fin n → Ω) := Measure.pi (fun _ => μ)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0
  have hp : MeasurePreserving e.symm (μ.prod ν)
      (Measure.pi (fun _ : Fin (n + 1) => μ)) := by
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm e
  have he (z : Ω × (Fin n → Ω)) :
      coordSum f (n + 1) (e.symm z) = f z.1 + coordSum f n z.2 := by
    simp [e, coordSum, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.sum_univ_succ]
  have hcomp := hp.integral_comp' (fun x => (coordSum f (n + 1) x) ^ 6)
  calc
    _ = ∫ z : Ω × (Fin n → Ω), (f z.1 + coordSum f n z.2) ^ 6 ∂(μ.prod ν) := by
      rw [← hcomp]
      simp_rw [he]
    _ = (∫ x, f x ^ 6 ∂μ) +
        15 * (∫ x, f x ^ 4 ∂μ) * (∫ x, coordSum f n x ^ 2 ∂ν) +
        20 * (∫ x, f x ^ 3 ∂μ) * (∫ x, coordSum f n x ^ 3 ∂ν) +
        15 * (∫ x, f x ^ 2 ∂μ) * (∫ x, coordSum f n x ^ 4 ∂ν) +
        (∫ x, coordSum f n x ^ 6 ∂ν) :=
      integral_add_sixth μ ν f (coordSum f n) hf (coordSum_memLp_top μ f hf n)
        hmean (coordSum_mean_zero μ f hf hmean n)
    _ = _ := by
      rw [coordSum_second μ f hf hmean n, coordSum_third μ f hf hmean n,
        coordSum_fourth μ f hf hmean n]
      ring

/-- Exact sixth moment of a sum of independent centered copies. -/
theorem coordSum_sixth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f ∞ μ)
    (hmean : (∫ x, f x ∂μ) = 0) (n : ℕ) :
    (∫ x, (coordSum f n x) ^ 6 ∂(Measure.pi (fun _ : Fin n => μ))) =
      (n : ℝ) * (∫ x, f x ^ 6 ∂μ) +
        15 * (n : ℝ) * ((n : ℝ) - 1) *
          (∫ x, f x ^ 4 ∂μ) * (∫ x, f x ^ 2 ∂μ) +
        10 * (n : ℝ) * ((n : ℝ) - 1) * (∫ x, f x ^ 3 ∂μ) ^ 2 +
        15 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
          (∫ x, f x ^ 2 ∂μ) ^ 3 := by
  induction n with
  | zero => simp [coordSum]
  | succ n ih =>
      rw [coordSum_sixth_succ μ f hf hmean n, ih]
      push_cast
      ring

#print axioms integral_add_sixth
#print axioms coordSum_sixth

end Maynard.SixthMoment
