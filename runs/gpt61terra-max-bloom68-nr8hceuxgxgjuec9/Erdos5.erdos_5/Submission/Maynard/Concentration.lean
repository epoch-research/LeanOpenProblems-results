import Mathlib

/-!
# Product-measure concentration for the Maynard test function

A probability distribution supported in `[0,T]` with mean `μ ≤ 1` has
variance at most `T`.  On a finite independent product, Chebyshev's
inequality gives a quantitative lower bound for the probability that the
sum of the coordinates lies below a prescribed threshold.  This is the
concentration step behind the large-dimensional Maynard test profile; it is
independent of primes and of the actual choice of profile.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ProbabilityTheory

namespace Maynard.Concentration

/-- On a product of `m` independent copies of a bounded probability law, the
upper tail beyond `m*μ+a` has probability at most `m*T/a²`. -/
theorem product_upper_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (T u a : ℝ) (hT : 0 ≤ T) (_hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hmean : (∫ x, f x ∂μ) = u)
    (hbound : ∀ᵐ x ∂μ, f x ∈ Set.Icc (0 : ℝ) T) (ha : 0 < a) (m : ℕ) :
    (Measure.pi (fun _ : Fin m => μ)).real
      {x : Fin m → Ω | (m : ℝ) * u + a < ∑ i, f (x i)} ≤
        (m : ℝ) * T / a ^ 2 := by
  let ν : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m => μ)
  let S : (Fin m → Ω) → ℝ := fun x => ∑ i, f (x i)
  have hfLp : MemLp f 2 μ := memLp_of_bounded hbound hf.aestronglyMeasurable 2
  have hcoord (i : Fin m) : MemLp (fun x : Fin m → Ω => f (x i)) 2 ν := by
    simpa only [Function.comp_def, ν] using
      (hfLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => μ) i))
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
  have hv : variance f μ ≤ T := by
    have hvar := variance_le_sub_mul_sub hbound hf.aemeasurable
    rw [hmean] at hvar
    have hmul : T * u ≤ T * 1 := mul_le_mul_of_nonneg_left hu1 hT
    nlinarith [sq_nonneg u]
  have hSvar : variance S ν ≤ (m : ℝ) * T := by
    have heq : variance S ν = (m : ℝ) * variance f μ := by
      have hh := variance_sum_pi (μ := fun _ : Fin m => μ) (X := fun _ => f)
        (fun _ => hfLp)
      change variance (∑ i : Fin m, (fun x : Fin m → Ω => f (x i))) ν = _ at hh
      have hfun : (∑ i : Fin m, (fun x : Fin m → Ω => f (x i))) = S := by
        funext x
        simp [S, Finset.sum_apply]
      rw [hfun] at hh
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hh
    rw [heq]
    exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
  let A : Set (Fin m → Ω) := {x | (m : ℝ) * u + a < S x}
  let B : Set (Fin m → Ω) := {x | a ≤ |S x - ∫ y, S y ∂ν|}
  have hsub : A ⊆ B := by
    intro x hx
    change (m : ℝ) * u + a < S x at hx
    change a ≤ |S x - ∫ y, S y ∂ν|
    rw [hSmean]
    have hd : a ≤ S x - (m : ℝ) * u := by linarith
    exact hd.trans (le_abs_self _)
  have hcheb : ν B ≤ ENNReal.ofReal (variance S ν / a ^ 2) :=
    meas_ge_le_variance_div_sq hSLp ha
  have hquot : variance S ν / a ^ 2 ≤ ((m : ℝ) * T) / a ^ 2 :=
    div_le_div_of_nonneg_right hSvar (sq_nonneg _)
  have hE : ν A ≤ ENNReal.ofReal ((m : ℝ) * T / a ^ 2) :=
    (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal hquot))
  have hreal := (ENNReal.toReal_le_toReal (measure_lt_top ν A).ne ENNReal.ofReal_ne_top).2 hE
  have hnonneg : 0 ≤ (m : ℝ) * T / a ^ 2 := by positivity
  simpa only [measureReal_def, ENNReal.toReal_ofReal hnonneg, ν, A, S] using hreal

/-- The complementary lower bound, formulated with an arbitrary threshold
strictly above the mean of the sum. -/
theorem product_good_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (T u threshold : ℝ) (hT : 0 ≤ T) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hmean : (∫ x, f x ∂μ) = u)
    (hbound : ∀ᵐ x ∂μ, f x ∈ Set.Icc (0 : ℝ) T) (m : ℕ)
    (hgap : (m : ℝ) * u < threshold) :
    1 - (m : ℝ) * T / (threshold - (m : ℝ) * u) ^ 2 ≤
      (Measure.pi (fun _ : Fin m => μ)).real
        {x : Fin m → Ω | (∑ i, f (x i)) ≤ threshold} := by
  let ν : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m => μ)
  let A : Set (Fin m → Ω) := {x | threshold < ∑ i, f (x i)}
  have htail := product_upper_tail μ f hf T u (threshold - (m : ℝ) * u)
    hT hu0 hu1 hmean hbound (by linarith) m
  have hA : ν.real A ≤ (m : ℝ) * T / (threshold - (m : ℝ) * u) ^ 2 := by
    have heq : (m : ℝ) * u + (threshold - (m : ℝ) * u) = threshold := by ring
    rw [heq] at htail
    exact htail
  have hS : Measurable (fun x : Fin m → Ω => ∑ i, f (x i)) := by
    apply Finset.measurable_sum
    intro i hi
    exact hf.comp (measurable_pi_apply i)
  have hmeas : MeasurableSet A := measurableSet_lt measurable_const hS
  have hcompl := probReal_compl_eq_one_sub (μ := ν) hmeas
  have heq : Aᶜ = {x : Fin m → Ω | (∑ i, f (x i)) ≤ threshold} := by
    ext x
    simp [A, not_lt]
  rw [heq] at hcompl
  linarith

#print axioms product_upper_tail
#print axioms product_good_probability

end Maynard.Concentration
