import Submission.Maynard.SharpConcentration

/-!
# A one-sided variance bound

Cantelli's one-sided Chebyshev inequality improves the product concentration
estimate used for the explicit Maynard variational witness.  This module is
independent of primes and applies to arbitrary square-integrable random
variables on a probability space.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ProbabilityTheory

namespace Maynard.Cantelli

/-- Cantelli's one-sided bound, with an arbitrary upper bound `B` on the
variance. -/
theorem upper_tail_of_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f 2 μ)
    (a B : ℝ) (ha : 0 < a) (hvar : variance f μ ≤ B) :
    μ.real {x | (∫ y, f y ∂μ) + a < f x} ≤ B / (B + a ^ 2) := by
  have hB : 0 ≤ B := (variance_nonneg f μ).trans hvar
  let t : ℝ := B / a
  have ht : 0 ≤ t := div_nonneg hB ha.le
  have hsum : 0 < a + t := by linarith
  let mean : ℝ := ∫ y, f y ∂μ
  let Y : Ω → ℝ := fun x => f x - mean + t
  have hY : MemLp Y 2 μ := by
    change MemLp ((f - fun _ => mean) + fun _ => t) 2 μ
    exact (hf.sub (memLp_const mean)).add (memLp_const t)
  have hmean : (∫ x, Y x ∂μ) = t := by
    have hfm : Integrable (fun x => f x - mean) μ :=
      (hf.integrable (by norm_num)).sub (integrable_const mean)
    change (∫ x, (f x - mean) + t ∂μ) = t
    rw [integral_add hfm (integrable_const t),
      integral_sub (hf.integrable (by norm_num)) (integrable_const mean)]
    simp [mean]
  have hvariance : variance Y μ = variance f μ := by
    have hfm : AEStronglyMeasurable (fun x => f x - mean) μ :=
      hf.aestronglyMeasurable.sub aestronglyMeasurable_const
    change variance (fun x => (f x - mean) + t) μ = variance f μ
    rw [variance_add_const hfm t, variance_sub_const hf.aestronglyMeasurable mean]
  have hintegral : (∫ x, (Y x) ^ 2 ∂μ) = variance f μ + t ^ 2 := by
    have h := variance_eq_sub hY
    rw [hvariance, hmean] at h
    change variance f μ = (∫ x, (Y x) ^ 2 ∂μ) - t ^ 2 at h
    linarith
  let A : Set Ω := {x | mean + a < f x}
  let D : Set Ω := {x | (a + t) ^ 2 ≤ (Y x) ^ 2}
  have hsub : A ⊆ D := by
    intro x hx
    change mean + a < f x at hx
    change (a + t) ^ 2 ≤ (Y x) ^ 2
    have hle : a + t ≤ Y x := by dsimp [Y]; linarith
    exact (sq_le_sq₀ hsum.le (hsum.le.trans hle)).2 hle
  have hmeasure : μ.real A ≤ μ.real D := measureReal_mono hsub (measure_ne_top μ D)
  have hmarkov : (a + t) ^ 2 * μ.real D ≤ variance f μ + t ^ 2 := by
    have h := mul_meas_ge_le_integral_of_nonneg
      (μ := μ) (f := fun x => (Y x) ^ 2)
      (Filter.Eventually.of_forall fun x => sq_nonneg _) hY.integrable_sq ((a + t) ^ 2)
    simpa only [hintegral, D] using h
  have htail : μ.real A ≤ (B + t ^ 2) / (a + t) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hsum)).2
    have hmul := mul_le_mul_of_nonneg_left hmeasure (sq_nonneg (a + t))
    nlinarith
  have halgebra : (B + t ^ 2) / (a + t) ^ 2 = B / (B + a ^ 2) := by
    dsimp [t]
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hden : B + a ^ 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp
    <;> ring
  simpa only [A, mean, halgebra] using htail

/-- The corresponding one-sided good-event bound for independent copies. -/
theorem product_good_probability_of_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : MemLp f 2 μ) (u V threshold : ℝ)
    (hmean : (∫ x, f x ∂μ) = u) (hvar : variance f μ ≤ V) (m : ℕ)
    (hgap : (m : ℝ) * u < threshold) :
    (threshold - (m : ℝ) * u) ^ 2 /
        ((m : ℝ) * V + (threshold - (m : ℝ) * u) ^ 2) ≤
      (Measure.pi (fun _ : Fin m => μ)).real
        {x : Fin m → Ω | (∑ i, f (x i)) ≤ threshold} := by
  let ν : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m => μ)
  let S : (Fin m → Ω) → ℝ := fun x => ∑ i, f (x i)
  have hV : 0 ≤ V := (variance_nonneg f μ).trans hvar
  have hcoord (i : Fin m) : MemLp (fun x : Fin m → Ω => f (x i)) 2 ν := by
    simpa only [Function.comp_def, ν] using
      (hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => μ) i))
  have hSLp : MemLp S 2 ν := by
    dsimp [S]
    exact memLp_finsetSum Finset.univ (fun i hi => hcoord i)
  have hSmean : (∫ x, S x ∂ν) = (m : ℝ) * u := by
    dsimp [S]
    rw [integral_finsetSum Finset.univ (fun i hi => (hcoord i).integrable (by norm_num))]
    have hcoordMean (i : Fin m) : (∫ x : Fin m → Ω, f (x i) ∂ν) = u := by
      simpa only [ν, hmean] using
        (integral_comp_eval (μ := fun _ : Fin m => μ) (i := i) hf.aestronglyMeasurable)
    simp only [hcoordMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSvar : variance S ν ≤ (m : ℝ) * V := by
    have heq : variance S ν = (m : ℝ) * variance f μ := by
      have hh := variance_sum_pi (μ := fun _ : Fin m => μ) (X := fun _ => f) (fun _ => hf)
      change variance (∑ i : Fin m, (fun x : Fin m → Ω => f (x i))) ν = _ at hh
      have hfun : (∑ i : Fin m, (fun x : Fin m → Ω => f (x i))) = S := by
        funext x
        simp [S, Finset.sum_apply]
      rw [hfun] at hh
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hh
    rw [heq]
    exact mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg _)
  let A : Set (Fin m → Ω) := {x | threshold < S x}
  have htail := upper_tail_of_variance ν S hSLp (threshold - (m : ℝ) * u)
    ((m : ℝ) * V) (by linarith) hSvar
  have hA : ν.real A ≤ (m : ℝ) * V /
      ((m : ℝ) * V + (threshold - (m : ℝ) * u) ^ 2) := by
    have heq : (m : ℝ) * u + (threshold - (m : ℝ) * u) = threshold := by ring
    rw [hSmean, heq] at htail
    exact htail
  have hS : AEMeasurable S ν := hSLp.aemeasurable
  have hmeas : NullMeasurableSet A ν := nullMeasurableSet_lt aemeasurable_const hS
  have hcompl := probReal_compl_eq_one_sub₀ (μ := ν) hmeas
  have heq : Aᶜ = {x : Fin m → Ω | (∑ i, f (x i)) ≤ threshold} := by
    ext x
    simp [A, S, not_lt]
  rw [heq] at hcompl
  have hden : 0 < (m : ℝ) * V + (threshold - (m : ℝ) * u) ^ 2 := by positivity
  have halgebra : 1 - (m : ℝ) * V /
      ((m : ℝ) * V + (threshold - (m : ℝ) * u) ^ 2) =
      (threshold - (m : ℝ) * u) ^ 2 /
        ((m : ℝ) * V + (threshold - (m : ℝ) * u) ^ 2) := by
    field_simp
    <;> ring
  rw [← halgebra]
  change 1 - (m : ℝ) * V /
      ((m : ℝ) * V + (threshold - (m : ℝ) * u) ^ 2) ≤
    ν.real {x : Fin m → Ω | (∑ i, f (x i)) ≤ threshold}
  rw [hcompl]
  linarith

#print axioms upper_tail_of_variance
#print axioms product_good_probability_of_variance

end Maynard.Cantelli
