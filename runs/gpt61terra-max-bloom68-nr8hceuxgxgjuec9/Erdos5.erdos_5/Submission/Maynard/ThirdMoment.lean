import Submission.Maynard.FourthMoment

/-!
# Third moments of independent centered coordinates

The third moment of a sum of independent centered bounded coordinates is the
sum of their third moments.  This complements the fourth-moment identity and
is used only for a sharper one-sided concentration certificate.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal ProbabilityTheory

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.ThirdMoment

open Maynard.FourthMoment

/-- The third moment of a sum on a product space, after both means vanish. -/
theorem integral_add_third {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω → ℝ) (g : Ξ → ℝ) (hf : MemLp f ∞ μ) (hg : MemLp g ∞ ν)
    (hfm : (∫ x, f x ∂μ) = 0) (hgm : (∫ x, g x ∂ν) = 0) :
    (∫ z : Ω × Ξ, (f z.1 + g z.2) ^ 3 ∂(μ.prod ν)) =
      (∫ x, f x ^ 3 ∂μ) + (∫ x, g x ^ 3 ∂ν) := by
  have hfI (a : ℕ) : Integrable (fun x => f x ^ a) μ :=
    (memLp_top_pow hf a).integrable (by simp)
  have hgI (b : ℕ) : Integrable (fun x => g x ^ b) ν :=
    (memLp_top_pow hg b).integrable (by simp)
  let F (a b : ℕ) : Ω × Ξ → ℝ := fun z => f z.1 ^ a * g z.2 ^ b
  have hI (a b : ℕ) : Integrable (F a b) (μ.prod ν) := (hfI a).mul_prod (hgI b)
  have hpoly : (fun z : Ω × Ξ => (f z.1 + g z.2) ^ 3) =
      F 3 0 + (fun z => 3 * F 2 1 z) + (fun z => 3 * F 1 2 z) + F 0 3 := by
    funext z
    simp only [Pi.add_apply]
    dsimp [F]
    ring
  rw [hpoly, integral_add' (((hI 3 0).add ((hI 2 1).const_mul 3)).add
      ((hI 1 2).const_mul 3)) (hI 0 3),
    integral_add' ((hI 3 0).add ((hI 2 1).const_mul 3)) ((hI 1 2).const_mul 3),
    integral_add' (hI 3 0) ((hI 2 1).const_mul 3)]
  simp_rw [integral_const_mul]
  dsimp only [F]
  have hprod (a b : ℕ) :
      (∫ z : Ω × Ξ, f z.1 ^ a * g z.2 ^ b ∂(μ.prod ν)) =
        (∫ x, f x ^ a ∂μ) * (∫ x, g x ^ b ∂ν) :=
    integral_prod_mul (fun x => f x ^ a) (fun x => g x ^ b)
  rw [hprod 3 0, hprod 2 1, hprod 1 2, hprod 0 3]
  simp only [pow_zero, pow_one, integral_const, probReal_univ, smul_eq_mul,
    one_mul, mul_one, hfm, hgm, mul_zero, zero_mul, add_zero]

/-- Recurrence obtained by adding one independent centered coordinate. -/
theorem coordSum_third_succ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f ∞ μ)
    (hmean : (∫ x, f x ∂μ) = 0) (n : ℕ) :
    (∫ x, (coordSum f (n + 1) x) ^ 3 ∂(Measure.pi (fun _ : Fin (n + 1) => μ))) =
      (∫ x, f x ^ 3 ∂μ) +
        (∫ x, (coordSum f n x) ^ 3 ∂(Measure.pi (fun _ : Fin n => μ))) := by
  let ν : Measure (Fin n → Ω) := Measure.pi (fun _ => μ)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0
  have hp : MeasurePreserving e.symm (μ.prod ν)
      (Measure.pi (fun _ : Fin (n + 1) => μ)) := by
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm e
  have he (z : Ω × (Fin n → Ω)) :
      coordSum f (n + 1) (e.symm z) = f z.1 + coordSum f n z.2 := by
    simp [e, coordSum, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.sum_univ_succ]
  have hcomp := hp.integral_comp' (fun x => (coordSum f (n + 1) x) ^ 3)
  calc
    _ = ∫ z : Ω × (Fin n → Ω), (f z.1 + coordSum f n z.2) ^ 3 ∂(μ.prod ν) := by
      rw [← hcomp]
      simp_rw [he]
    _ = _ := integral_add_third μ ν f (coordSum f n) hf (coordSum_memLp_top μ f hf n)
      hmean (coordSum_mean_zero μ f hf hmean n)

/-- Exact third moment of a sum of independent centered copies. -/
theorem coordSum_third {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f ∞ μ)
    (hmean : (∫ x, f x ∂μ) = 0) (n : ℕ) :
    (∫ x, (coordSum f n x) ^ 3 ∂(Measure.pi (fun _ : Fin n => μ))) =
      (n : ℝ) * (∫ x, f x ^ 3 ∂μ) := by
  induction n with
  | zero => simp [coordSum]
  | succ n ih =>
      rw [coordSum_third_succ μ f hf hmean n, ih]
      push_cast
      ring

#print axioms integral_add_third
#print axioms coordSum_third

end Maynard.ThirdMoment
