import Submission.Maynard.Concentration

/-!
# Concentration using an explicit variance

This variant of the product-measure estimate accepts a variance bound
instead of the much coarser full-support bound.  It is independent of the
prime sieve and of the specific one-dimensional profile.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ProbabilityTheory

namespace Maynard.SharpConcentration

/-- Product upper tail controlled by any bound on the coordinate variance. -/
theorem product_upper_tail_of_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : MemLp f 2 μ) (u V a : ℝ)
    (hmean : (∫ x, f x ∂μ) = u) (hvar : variance f μ ≤ V)
    (ha : 0 < a) (m : ℕ) :
    (Measure.pi (fun _ : Fin m => μ)).real
      {x : Fin m → Ω | (m : ℝ) * u + a < ∑ i, f (x i)} ≤
        (m : ℝ) * V / a ^ 2 := by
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
  let A : Set (Fin m → Ω) := {x | (m : ℝ) * u + a < S x}
  let B : Set (Fin m → Ω) := {x | a ≤ |S x - ∫ y, S y ∂ν|}
  have hsub : A ⊆ B := by
    intro x hx
    change (m : ℝ) * u + a < S x at hx
    change a ≤ |S x - ∫ y, S y ∂ν|
    rw [hSmean]
    exact (show a ≤ S x - (m : ℝ) * u by linarith).trans (le_abs_self _)
  have hcheb : ν B ≤ ENNReal.ofReal (variance S ν / a ^ 2) :=
    meas_ge_le_variance_div_sq hSLp ha
  have hquot : variance S ν / a ^ 2 ≤ ((m : ℝ) * V) / a ^ 2 :=
    div_le_div_of_nonneg_right hSvar (sq_nonneg _)
  have hE : ν A ≤ ENNReal.ofReal ((m : ℝ) * V / a ^ 2) :=
    (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal hquot))
  have hreal := (ENNReal.toReal_le_toReal (measure_lt_top ν A).ne ENNReal.ofReal_ne_top).2 hE
  have hnonneg : 0 ≤ (m : ℝ) * V / a ^ 2 := by positivity
  simpa only [measureReal_def, ENNReal.toReal_ofReal hnonneg, ν, A, S] using hreal

/-- Complementary lower bound for the good event. -/
theorem product_good_probability_of_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : MemLp f 2 μ) (u V threshold : ℝ)
    (hmean : (∫ x, f x ∂μ) = u) (hvar : variance f μ ≤ V) (m : ℕ)
    (hgap : (m : ℝ) * u < threshold) :
    1 - (m : ℝ) * V / (threshold - (m : ℝ) * u) ^ 2 ≤
      (Measure.pi (fun _ : Fin m => μ)).real
        {x : Fin m → Ω | (∑ i, f (x i)) ≤ threshold} := by
  let ν : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m => μ)
  let A : Set (Fin m → Ω) := {x | threshold < ∑ i, f (x i)}
  have htail := product_upper_tail_of_variance μ f hf u V (threshold - (m : ℝ) * u)
    hmean hvar (by linarith) m
  have hA : ν.real A ≤ (m : ℝ) * V / (threshold - (m : ℝ) * u) ^ 2 := by
    have heq : (m : ℝ) * u + (threshold - (m : ℝ) * u) = threshold := by ring
    rw [heq] at htail
    exact htail
  have hS : AEMeasurable (fun x : Fin m → Ω => ∑ i, f (x i)) ν := by
    exact (memLp_finsetSum Finset.univ (fun i hi => by
      simpa only [Function.comp_def, ν] using
        (hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => μ) i)))).aemeasurable
  have hmeas : NullMeasurableSet A ν := nullMeasurableSet_lt aemeasurable_const hS
  have hcompl := probReal_compl_eq_one_sub₀ (μ := ν) hmeas
  have heq : Aᶜ = {x : Fin m → Ω | (∑ i, f (x i)) ≤ threshold} := by
    ext x
    simp [A, not_lt]
  rw [heq] at hcompl
  linarith

#print axioms product_upper_tail_of_variance
#print axioms product_good_probability_of_variance

end Maynard.SharpConcentration
