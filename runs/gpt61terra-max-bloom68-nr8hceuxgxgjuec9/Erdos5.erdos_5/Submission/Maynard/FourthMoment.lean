import Submission.Maynard.Cantelli

/-!
# Fourth moments of independent bounded coordinates

This file proves the fourth-moment identity for sums of independent copies
of an essentially bounded centered random variable, and derives an elementary
one-sided fourth-moment concentration estimate.  It is independent of primes.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal ProbabilityTheory

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.FourthMoment

/-- Powers of an essentially bounded function remain essentially bounded. -/
theorem memLp_top_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : MemLp f ∞ μ) (n : ℕ) :
    MemLp (fun x => f x ^ n) ∞ μ := by
  induction n with
  | zero => simpa using (memLp_const (μ := μ) (1 : ℝ))
  | succ n ih =>
      have h : MemLp ((fun x => f x ^ n) * f) ∞ μ := hf.mul ih
      simp only [pow_succ]
      have heq : (fun x => f x ^ n * f x) = (fun x => f x ^ n) * f := by
        funext x
        rfl
      rw [heq]
      exact h

/-- The sum of coordinate copies. -/
noncomputable def coordSum {Ω : Type*} (f : Ω → ℝ) (n : ℕ) (x : Fin n → Ω) : ℝ :=
  ∑ i, f (x i)

/-- A finite sum of bounded coordinate copies is essentially bounded. -/
theorem coordSum_memLp_top {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f ∞ μ) (n : ℕ) :
    MemLp (coordSum f n) ∞ (Measure.pi (fun _ : Fin n => μ)) := by
  have hcoord (i : Fin n) : MemLp (fun x : Fin n → Ω => f (x i)) ∞
      (Measure.pi (fun _ : Fin n => μ)) := by
    simpa only [Function.comp_def] using
      (hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i))
  have hsum := memLp_finsetSum Finset.univ (fun i _ => hcoord i)
  have heq : (fun x : Fin n → Ω => ∑ i, f (x i)) = coordSum f n := by
    funext x
    rfl
  rw [heq] at hsum
  exact hsum

/-- Zero mean is inherited by every finite coordinate sum. -/
theorem coordSum_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f ∞ μ)
    (hmean : (∫ x, f x ∂μ) = 0) (n : ℕ) :
    (∫ x, coordSum f n x ∂(Measure.pi (fun _ : Fin n => μ))) = 0 := by
  have hcoord (i : Fin n) : MemLp (fun x : Fin n → Ω => f (x i)) ∞
      (Measure.pi (fun _ : Fin n => μ)) := by
    simpa only [Function.comp_def] using
      (hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i))
  unfold coordSum
  rw [integral_finsetSum Finset.univ (fun i _ => (hcoord i).integrable (by simp))]
  have heval (i : Fin n) : (∫ x : Fin n → Ω, f (x i)
      ∂(Measure.pi (fun _ : Fin n => μ))) = 0 := by
    simpa only [hmean] using
      (integral_comp_eval (μ := fun _ : Fin n => μ) (i := i) hf.aestronglyMeasurable)
  simp only [heval, Finset.sum_const_zero]

/-- The second moment of a centered coordinate sum is the sum of the
individual second moments. -/
theorem coordSum_second {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f ∞ μ)
    (hmean : (∫ x, f x ∂μ) = 0) (n : ℕ) :
    (∫ x, (coordSum f n x) ^ 2 ∂(Measure.pi (fun _ : Fin n => μ))) =
      (n : ℝ) * ∫ x, f x ^ 2 ∂μ := by
  let ν : Measure (Fin n → Ω) := Measure.pi (fun _ => μ)
  have hf2 : MemLp f 2 μ := hf.mono_exponent (by simp)
  have hsum : MemLp (coordSum f n) ∞ ν := coordSum_memLp_top μ f hf n
  have hmeanSum : (∫ x, coordSum f n x ∂ν) = 0 :=
    coordSum_mean_zero μ f hf hmean n
  have hv0 := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => f) (fun _ => hf2)
  have hfun : (∑ i : Fin n, fun x : Fin n → Ω => f (x i)) = coordSum f n := by
    funext x
    simp [coordSum]
  rw [hfun] at hv0
  have hv : variance (coordSum f n) ν = (n : ℝ) * variance f μ := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ν] using hv0
  have hvf : variance f μ = ∫ x, f x ^ 2 ∂μ := by
    rw [variance_eq_integral hf.aemeasurable, hmean]
    simp
  have hvs : variance (coordSum f n) ν = ∫ x, (coordSum f n x) ^ 2 ∂ν := by
    rw [variance_eq_integral hsum.aemeasurable, hmeanSum]
    simp
  rw [hvs, hvf] at hv
  exact hv

/-- The fourth moment of a sum on a product space, after both means vanish. -/
theorem integral_add_fourth {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω → ℝ) (g : Ξ → ℝ) (hf : MemLp f ∞ μ) (hg : MemLp g ∞ ν)
    (hfm : (∫ x, f x ∂μ) = 0) (hgm : (∫ x, g x ∂ν) = 0) :
    (∫ z : Ω × Ξ, (f z.1 + g z.2) ^ 4 ∂(μ.prod ν)) =
      (∫ x, f x ^ 4 ∂μ) +
        6 * (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂ν) +
        (∫ x, g x ^ 4 ∂ν) := by
  have hfI (a : ℕ) : Integrable (fun x => f x ^ a) μ :=
    (memLp_top_pow hf a).integrable (by simp)
  have hgI (b : ℕ) : Integrable (fun x => g x ^ b) ν :=
    (memLp_top_pow hg b).integrable (by simp)
  let F (a b : ℕ) : Ω × Ξ → ℝ := fun z => f z.1 ^ a * g z.2 ^ b
  have hI (a b : ℕ) : Integrable (F a b) (μ.prod ν) := (hfI a).mul_prod (hgI b)
  have hpoly : (fun z : Ω × Ξ => (f z.1 + g z.2) ^ 4) =
      F 4 0 + (fun z => 4 * F 3 1 z) + (fun z => 6 * F 2 2 z) +
        (fun z => 4 * F 1 3 z) + F 0 4 := by
    funext z
    simp only [Pi.add_apply]
    dsimp [F]
    ring
  rw [hpoly, integral_add' (((hI 4 0).add ((hI 3 1).const_mul 4)).add
      ((hI 2 2).const_mul 6) |>.add ((hI 1 3).const_mul 4)) (hI 0 4),
    integral_add' (((hI 4 0).add ((hI 3 1).const_mul 4)).add
      ((hI 2 2).const_mul 6)) ((hI 1 3).const_mul 4),
    integral_add' ((hI 4 0).add ((hI 3 1).const_mul 4)) ((hI 2 2).const_mul 6),
    integral_add' (hI 4 0) ((hI 3 1).const_mul 4)]
  simp_rw [integral_const_mul]
  dsimp only [F]
  have hprod (a b : ℕ) :
      (∫ z : Ω × Ξ, f z.1 ^ a * g z.2 ^ b ∂(μ.prod ν)) =
        (∫ x, f x ^ a ∂μ) * (∫ x, g x ^ b ∂ν) :=
    integral_prod_mul (fun x => f x ^ a) (fun x => g x ^ b)
  rw [hprod 4 0, hprod 3 1, hprod 2 2, hprod 1 3, hprod 0 4]
  simp only [pow_zero, pow_one, integral_const, probReal_univ, smul_eq_mul,
    one_mul, mul_one, hfm, hgm, mul_zero, zero_mul, add_zero]
  ring

/-- Adding one independent coordinate gives the fourth-moment recurrence. -/
theorem coordSum_fourth_succ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f ∞ μ)
    (hmean : (∫ x, f x ∂μ) = 0) (n : ℕ) :
    (∫ x, (coordSum f (n + 1) x) ^ 4 ∂(Measure.pi (fun _ : Fin (n + 1) => μ))) =
      (∫ x, f x ^ 4 ∂μ) +
        6 * (n : ℝ) * (∫ x, f x ^ 2 ∂μ) ^ 2 +
        (∫ x, (coordSum f n x) ^ 4 ∂(Measure.pi (fun _ : Fin n => μ))) := by
  let ν : Measure (Fin n → Ω) := Measure.pi (fun _ => μ)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0
  have hp : MeasurePreserving e.symm (μ.prod ν)
      (Measure.pi (fun _ : Fin (n + 1) => μ)) := by
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm e
  have he (z : Ω × (Fin n → Ω)) :
      coordSum f (n + 1) (e.symm z) = f z.1 + coordSum f n z.2 := by
    simp [e, coordSum, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.sum_univ_succ]
  have hcomp := hp.integral_comp' (fun x => (coordSum f (n + 1) x) ^ 4)
  calc
    _ = ∫ z : Ω × (Fin n → Ω), (f z.1 + coordSum f n z.2) ^ 4 ∂(μ.prod ν) := by
      rw [← hcomp]
      simp_rw [he]
    _ = (∫ x, f x ^ 4 ∂μ) +
        6 * (∫ x, f x ^ 2 ∂μ) * (∫ x, coordSum f n x ^ 2 ∂ν) +
        (∫ x, coordSum f n x ^ 4 ∂ν) :=
      integral_add_fourth μ ν f (coordSum f n) hf (coordSum_memLp_top μ f hf n)
        hmean (coordSum_mean_zero μ f hf hmean n)
    _ = _ := by
      rw [coordSum_second μ f hf hmean n]
      ring

/-- Exact fourth moment of a sum of independent centered copies. -/
theorem coordSum_fourth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f ∞ μ)
    (hmean : (∫ x, f x ∂μ) = 0) (n : ℕ) :
    (∫ x, (coordSum f n x) ^ 4 ∂(Measure.pi (fun _ : Fin n => μ))) =
      (n : ℝ) * (∫ x, f x ^ 4 ∂μ) +
        3 * (n : ℝ) * ((n : ℝ) - 1) * (∫ x, f x ^ 2 ∂μ) ^ 2 := by
  induction n with
  | zero => simp [coordSum]
  | succ n ih =>
      rw [coordSum_fourth_succ μ f hf hmean n, ih]
      push_cast
      ring

#print axioms coordSum_fourth


#print axioms memLp_top_pow
#print axioms coordSum_mean_zero
#print axioms coordSum_second
#print axioms integral_add_fourth

end Maynard.FourthMoment
