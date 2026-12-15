import Submission.Maynard.LayeredWitness

/-!
# A simplex step profile with independent cutoff

The earlier test tied the unscaled simplex cutoff to the dimension.  This
module keeps the cutoff `T` independent.  It proves the exact slice formula,
the unrestricted mass upper bound, and the seven-layer lower bound.  These
are analytic inequalities; no numerical choice or prime claim is made here.
-/

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators ENNReal

namespace Maynard.ScaledStep

open Maynard.VariationalStep Maynard.ProfileMeasure Maynard.ProductDensity
open Maynard.SimplexTest Maynard.LayeredWitness

/-- Product profile restricted by an arbitrary unscaled simplex cutoff. -/
noncomputable def test (k : ℕ) (T : ℝ) (x : Fin k → ℝ) : ℝ :=
  if (∑ i, x i) ≤ T then ∏ i, g (x i) else 0

noncomputable def mass (k : ℕ) (T : ℝ) : ℝ := ∫ x : Fin k → ℝ, test k T x ^ 2

noncomputable def slice (m : ℕ) (T : ℝ) (x : Fin m → ℝ) : ℝ :=
  ∫ t : ℝ, test (m + 1) T (Fin.cons t x)

noncomputable def sliceMass (m : ℕ) (T : ℝ) : ℝ :=
  ∫ x : Fin m → ℝ, slice m T x ^ 2

theorem measurable_test (k : ℕ) (T : ℝ) : Measurable (test k T) := by
  classical
  unfold test
  apply Measurable.ite
  · exact measurableSet_le (measurable_sum k) measurable_const
  · apply Finset.measurable_prod
    intro i hi
    exact measurable_g.comp (measurable_pi_apply i)
  · exact measurable_const

theorem test_sq_le_productSq (k : ℕ) (T : ℝ) (x : Fin k → ℝ) :
    test k T x ^ 2 ≤ productSq k x := by
  classical
  by_cases hx : (∑ i, x i) ≤ T
  · simp only [test, hx, if_true, productSq, Finset.prod_pow]
    exact le_rfl
  · simpa [test, hx] using productSq_nonneg k x

theorem integrable_test_sq (k : ℕ) (T : ℝ) :
    Integrable (fun x : Fin k → ℝ => test k T x ^ 2) := by
  apply (integrable_productSq k).mono' ((measurable_test k T).pow_const 2).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact test_sq_le_productSq k T x

/-- The mass is bounded by the unrestricted product mass independently of
where the simplex cutoff is placed. -/
theorem mass_le (k : ℕ) (T : ℝ) : mass k T ≤ (127 / 320 : ℝ) ^ k := by
  have h := integral_mono (integrable_test_sq k T) (integrable_productSq k)
    (fun x => test_sq_le_productSq k T x)
  change mass k T ≤ ∫ x : Fin k → ℝ, ∏ i, g (x i) ^ 2 at h
  have heq : (∫ x : Fin k → ℝ, ∏ i, g (x i) ^ 2) = (127 / 320 : ℝ) ^ k := by
    calc
      _ = (∫ t : ℝ, g t ^ 2) ^ k := by
        simpa only [Fintype.card_fin] using
          (integral_fintype_prod_volume_eq_pow (ι := Fin k) (fun t : ℝ => g t ^ 2))
      _ = _ := by rw [integral_g_sq]
  exact h.trans_eq heq

/-- Increasing the cutoff beyond the dimension can only increase the
squared mass, so the general test has positive mass in this range. -/
theorem mass_ge_original (k : ℕ) (T : ℝ) (hT : (k : ℝ) ≤ T) :
    Maynard.SimplexTest.I k ≤ mass k T := by
  have hpoint (x : Fin k → ℝ) :
      Maynard.SimplexTest.test k x ^ 2 ≤ test k T x ^ 2 := by
    by_cases hx : (∑ i, x i) ≤ (k : ℝ)
    · have hxT : (∑ i, x i) ≤ T := hx.trans hT
      simp [Maynard.SimplexTest.test, test, hx, hxT]
    · simpa [Maynard.SimplexTest.test, hx] using sq_nonneg (test k T x)
  exact integral_mono (Maynard.SimplexTest.integrable_test_sq k) (integrable_test_sq k T) hpoint

theorem mass_pos (k : ℕ) (T : ℝ) (hT : (k : ℝ) ≤ T) : 0 < mass k T :=
  (Maynard.SimplexTest.I_pos k).trans_le (mass_ge_original k T hT)

/-- Exact first-coordinate slice for the independent cutoff. -/
theorem slice_formula (m : ℕ) (T : ℝ) (x : Fin m → ℝ) :
    slice m T x = truncated (T - ∑ i, x i) * ∏ i, g (x i) := by
  classical
  unfold slice test truncated
  have hs (t : ℝ) : (∑ i : Fin (m + 1), Fin.cons t x i) = t + ∑ i, x i := by

    rw [Fin.sum_univ_succ]
    simp
  have hp (t : ℝ) : (∏ i : Fin (m + 1), g ((Fin.cons t x : Fin (m + 1) → ℝ) i)) =
      g t * ∏ i, g (x i) := by
    rw [Fin.prod_univ_succ]
    simp
  simp_rw [hs, hp]
  have hfun : (fun t : ℝ =>
      if t + ∑ i, x i ≤ T then g t * ∏ i, g (x i) else 0) =
      fun t => ((Set.Iic (T - ∑ i, x i)).indicator g t) * ∏ i, g (x i) := by
    funext t
    by_cases ht : t ≤ T - ∑ i, x i
    · have ht' : t + ∑ i, x i ≤ T := by linarith
      simp [ht, ht']
    · have ht' : ¬ t + ∑ i, x i ≤ T := by linarith
      simp [ht, ht']
  rw [hfun, integral_mul_const]

theorem measurable_slice (m : ℕ) (T : ℝ) : Measurable (slice m T) := by
  have hprod : Measurable (fun x : Fin m → ℝ => ∏ i, g (x i)) := by
    apply Finset.measurable_prod
    intro i hi
    exact measurable_g.comp (measurable_pi_apply i)
  have hcut : Measurable (fun x : Fin m → ℝ => truncated (T - ∑ i, x i)) :=
    measurable_truncated.comp (measurable_const.sub (measurable_sum m))
  have heq : slice m T = fun x => truncated (T - ∑ i, x i) * ∏ i, g (x i) := by
    funext x
    exact slice_formula m T x
  rw [heq]
  exact hcut.mul hprod

theorem slice_sq_le (m : ℕ) (T : ℝ) (x : Fin m → ℝ) :
    slice m T x ^ 2 ≤ (7 / 5 : ℝ) ^ 2 * productSq m x := by
  have hc : truncated (T - ∑ i, x i) ^ 2 ≤ (7 / 5 : ℝ) ^ 2 :=
    (sq_le_sq₀ (truncated_nonneg _) (by norm_num)).2 (truncated_le _)
  have hp := mul_le_mul_of_nonneg_right hc (productSq_nonneg m x)
  simpa only [slice_formula, mul_pow, productSq, Finset.prod_pow] using hp

theorem integrable_slice_sq (m : ℕ) (T : ℝ) :
    Integrable (fun x : Fin m → ℝ => slice m T x ^ 2) := by
  apply ((integrable_productSq m).const_mul ((7 / 5 : ℝ) ^ 2)).mono'
    ((measurable_slice m T).pow_const 2).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact slice_sq_le m T x

/-- The event that an independently placed cutoff completes a given layer. -/
def good (m : ℕ) (T : ℝ) (j : Fin 7) : Set (Fin m → ℝ) :=
  {x | (∑ i, x i) ≤ T - upper j}

theorem measurable_good (m : ℕ) (T : ℝ) (j : Fin 7) : MeasurableSet (good m T j) :=
  measurableSet_le (measurable_sum m) measurable_const

theorem mem_good_iff (m : ℕ) (T : ℝ) (j : Fin 7) (x : Fin m → ℝ) :
    x ∈ good m T j ↔ upper j ≤ T - ∑ i, x i := by
  change (∑ i, x i) ≤ T - upper j ↔ _
  constructor <;> intro h <;> linarith

/-- Seven simultaneous partial-slice contributions, for any cutoff. -/
theorem weighted_layers_le_sliceMass (m : ℕ) (T : ℝ) :
    (∑ j : Fin 7, layerWeight j * ∫ x in good m T j, productSq m x) ≤ sliceMass m T := by
  let f : Fin 7 → (Fin m → ℝ) → ℝ :=
    fun j x => layerWeight j * (good m T j).indicator (productSq m) x
  have hf (j : Fin 7) : Integrable (f j) := by
    exact ((integrable_productSq m).indicator (measurable_good m T j)).const_mul (layerWeight j)
  have hpoint (x : Fin m → ℝ) : (∑ j, f j x) ≤ slice m T x ^ 2 := by
    let a : ℝ := T - ∑ i, x i
    have heq : (∑ j, f j x) = layerValue a * productSq m x := by
      rw [layerValue, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : x ∈ good m T j
      · have hcut : upper j ≤ a := (mem_good_iff m T j x).mp h
        simp [f, h, hcut]
      · have hcut : ¬ upper j ≤ a := fun hc => h ((mem_good_iff m T j x).mpr hc)
        simp [f, h, hcut]
    rw [heq, slice_formula, mul_pow, ← Finset.prod_pow]
    exact mul_le_mul_of_nonneg_right (layerValue_le_truncated_sq a) (productSq_nonneg m x)
  have hmono := integral_mono (integrable_finsetSum Finset.univ (fun j _ => hf j))
    (integrable_slice_sq m T) hpoint
  have heq : (∫ x : Fin m → ℝ, ∑ j, f j x) =
      ∑ j : Fin 7, layerWeight j * ∫ x in good m T j, productSq m x := by
    rw [integral_finsetSum Finset.univ (fun j _ => hf j)]
    apply Finset.sum_congr rfl
    intro j hj
    change (∫ x, layerWeight j * (good m T j).indicator (productSq m) x) = _
    rw [integral_const_mul, integral_indicator (measurable_good m T j)]
  rw [heq] at hmono
  exact hmono

#print axioms mass_le
#print axioms slice_formula
#print axioms integrable_slice_sq
#print axioms weighted_layers_le_sliceMass

end Maynard.ScaledStep
