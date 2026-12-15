import Submission.Maynard.CantelliWitness

/-!
# A seven-layer Maynard variational witness

The previous one-sided concentration certificate counts only slices that
contain the entire seven-step profile.  Here every completed step contributes
its increment to the squared slice.  Seven nested good events, each controlled
by the already proved Cantelli inequality, certify a strict detector margin in
1,181 dimensions.  No new prime-distribution input is used.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal BoundedContinuousFunction

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.LayeredWitness

open Maynard.VariationalStep Maynard.ProfileMeasure Maynard.ProfileVariance
open Maynard.ProductDensity Maynard.SimplexTest Maynard.SimplexScale
open Maynard.PiecewiseTest Maynard.SmoothSimplex Maynard.SmoothIntegration

/-- The contribution of one step to a truncated one-dimensional profile. -/
noncomputable def truncatedBlock (a : ℝ) (j : Fin 7) : ℝ :=
  ∫ t : ℝ, (Set.Iic a).indicator ((block j).indicator (fun _ => amplitude j)) t

theorem integrable_truncatedBlock (a : ℝ) (j : Fin 7) :
    Integrable ((Set.Iic a).indicator ((block j).indicator (fun _ => amplitude j))) :=
  (integrable_block_const j (amplitude j)).indicator measurableSet_Iic

theorem truncated_eq_sum (a : ℝ) :
    truncated a = ∑ j : Fin 7, truncatedBlock a j := by
  have heq : (Set.Iic a).indicator g =
      ∑ j : Fin 7, (Set.Iic a).indicator ((block j).indicator (fun _ => amplitude j)) := by
    funext t
    by_cases ht : t ≤ a
    · simp [g, ht, Set.indicator_of_mem, Finset.sum_apply]
    · simp [ht, Set.indicator_of_notMem, Finset.sum_apply]
  unfold truncated
  rw [heq]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum Finset.univ (fun j _ => integrable_truncatedBlock a j)]
  rfl

theorem truncatedBlock_nonneg (a : ℝ) (j : Fin 7) : 0 ≤ truncatedBlock a j := by
  apply integral_nonneg
  intro t
  by_cases ht : t ≤ a <;> by_cases hj : t ∈ block j <;>
    simp [ht, hj, amplitude_nonneg]

theorem truncatedBlock_full (a : ℝ) (j : Fin 7) (ha : upper j ≤ a) :
    truncatedBlock a j = 1 / 5 := by
  have heq : (Set.Iic a).indicator ((block j).indicator (fun _ => amplitude j)) =
      (block j).indicator (fun _ => amplitude j) := by
    funext t
    by_cases ht : t ∈ block j
    · have hta : t ≤ a := ht.2.trans ha
      simp [ht, hta]
    · simp [ht]
  unfold truncatedBlock
  rw [heq, integral_block_const]
  fin_cases j <;>
    norm_num [upper, lower, amplitude, Real.rpow_neg, Real.rpow_natCast]

/-- Completing the first `j+1` steps yields at least `(j+1)/5` of the
profile integral. -/
theorem truncated_step_lower (j : Fin 7) :
    ((j.val : ℝ) + 1) / 5 ≤ truncated (upper j) := by
  rw [truncated_eq_sum]
  have hsum : (∑ i : Fin 7, if upper i ≤ upper j then (1 / 5 : ℝ) else 0) ≤
      ∑ i : Fin 7, truncatedBlock (upper j) i := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : upper i ≤ upper j
    · simp [h, truncatedBlock_full _ _ h]
    · simpa [h] using truncatedBlock_nonneg (upper j) i
  have hnum : (∑ i : Fin 7, if upper i ≤ upper j then (1 / 5 : ℝ) else 0) =
      ((j.val : ℝ) + 1) / 5 := by
    fin_cases j <;> norm_num [Fin.sum_univ_succ, upper]
  rwa [hnum] at hsum

theorem truncated_mono {a b : ℝ} (hab : a ≤ b) : truncated a ≤ truncated b := by
  unfold truncated
  apply integral_mono (integrable_truncated_integrand a) (integrable_truncated_integrand b)
  intro t
  by_cases ha : t ≤ a
  · have hb : t ≤ b := ha.trans hab
    simp [ha, hb]
  · by_cases hb : t ≤ b
    · simpa [ha, hb] using g_nonneg t
    · simp [ha, hb]

/-- Increment in the square of the completed profile after the next step. -/
noncomputable def layerWeight (j : Fin 7) : ℝ := ((2 * j.val + 1 : ℕ) : ℝ) / 25

noncomputable def layerValue (a : ℝ) : ℝ :=
  ∑ j : Fin 7, if upper j ≤ a then layerWeight j else 0

theorem layerWeight_nonneg (j : Fin 7) : 0 ≤ layerWeight j := by
  unfold layerWeight
  positivity

/-- The layer sum does not exceed the square of the actually completed
profile, even when the cutoff falls between step endpoints. -/
theorem layerValue_le_truncated_sq (a : ℝ) : layerValue a ≤ truncated a ^ 2 := by
  classical
  let S := (Finset.univ : Finset (Fin 7)).filter (fun j => upper j ≤ a)
  by_cases hS : S.Nonempty
  · let j := S.max' hS
    have hjS : j ∈ S := Finset.max'_mem S hS
    have hj : upper j ≤ a := (Finset.mem_filter.mp hjS).2
    have hmax : ∀ i : Fin 7, j < i → ¬ upper i ≤ a := by
      intro i hji hi
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      exact (not_le_of_gt hji) (Finset.le_max' S i hiS)
    have hsum : layerValue a ≤
        ∑ i : Fin 7, if i ≤ j then layerWeight i else 0 := by
      unfold layerValue
      apply Finset.sum_le_sum
      intro i hi
      by_cases hij : i ≤ j
      · by_cases hia : upper i ≤ a
        · simp [hij, hia]
        · simpa [hij, hia] using layerWeight_nonneg i
      · have hia := hmax i (lt_of_not_ge hij)
        simp [hij, hia]
    have hnum' (q : Fin 7) : (∑ i : Fin 7, if i ≤ q then layerWeight i else 0) =
        (((q.val : ℝ) + 1) / 5) ^ 2 := by
      fin_cases q <;> norm_num [Fin.sum_univ_succ, layerWeight, Fin.le_def]
    have hnum := hnum' j
    have htrunc : ((j.val : ℝ) + 1) / 5 ≤ truncated a :=
      (truncated_step_lower j).trans (truncated_mono hj)
    have hsq : (((j.val : ℝ) + 1) / 5) ^ 2 ≤ truncated a ^ 2 :=
      (sq_le_sq₀ (by positivity) (truncated_nonneg a)).2 htrunc
    rw [hnum] at hsum
    exact hsum.trans hsq
  · have heq : layerValue a = 0 := by
      unfold layerValue
      apply Finset.sum_eq_zero
      intro i hi
      have hia : ¬ upper i ≤ a := by
        intro h
        exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
      simp [hia]
    rw [heq]
    exact sq_nonneg _

/-- The event that a slice contains the first `j+1` profile steps. -/
def good (m : ℕ) (j : Fin 7) : Set (Fin m → ℝ) :=
  {x | (∑ i, x i) ≤ ((m + 1 : ℕ) : ℝ) - upper j}

theorem measurable_good (m : ℕ) (j : Fin 7) : MeasurableSet (good m j) :=
  measurableSet_le (measurable_sum m) measurable_const

theorem mem_good_iff (m : ℕ) (j : Fin 7) (x : Fin m → ℝ) :
    x ∈ good m j ↔ upper j ≤ ((m + 1 : ℕ) : ℝ) - ∑ i, x i := by
  change (∑ i, x i) ≤ ((m + 1 : ℕ) : ℝ) - upper j ↔ _
  constructor <;> intro h <;> linarith

/-- All seven layer contributions fit simultaneously beneath the squared
slice. -/
theorem weighted_layers_le_J (m : ℕ) :
    (∑ j : Fin 7, layerWeight j * ∫ x in good m j, productSq m x) ≤ J m := by
  let f : Fin 7 → (Fin m → ℝ) → ℝ :=
    fun j x => layerWeight j * (good m j).indicator (productSq m) x
  have hf (j : Fin 7) : Integrable (f j) := by
    exact ((integrable_productSq m).indicator (measurable_good m j)).const_mul (layerWeight j)
  have hpoint (x : Fin m → ℝ) : (∑ j, f j x) ≤ slice m x ^ 2 := by
    let a : ℝ := ((m + 1 : ℕ) : ℝ) - ∑ i, x i
    have heq : (∑ j, f j x) = layerValue a * productSq m x := by
      rw [layerValue, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : x ∈ good m j
      · have hcut : upper j ≤ a := (mem_good_iff m j x).mp h
        simp [f, h, hcut]
      · have hcut : ¬ upper j ≤ a := fun hc => h ((mem_good_iff m j x).mpr hc)
        simp [f, h, hcut]
    rw [heq, slice_formula, mul_pow]
    have ha : truncated ((m : ℝ) + 1 - ∑ i, x i) = truncated a := by
      simp only [a, Nat.cast_add, Nat.cast_one]
    rw [ha, ← Finset.prod_pow]
    exact mul_le_mul_of_nonneg_right (layerValue_le_truncated_sq a) (productSq_nonneg m x)
  have hmono := integral_mono (integrable_finsetSum Finset.univ (fun j _ => hf j))
    (integrable_slice_sq m) hpoint
  have heq : (∫ x : Fin m → ℝ, ∑ j, f j x) =
      ∑ j : Fin 7, layerWeight j * ∫ x in good m j, productSq m x := by
    rw [integral_finsetSum Finset.univ (fun j _ => hf j)]
    apply Finset.sum_congr rfl
    intro j hj
    change (∫ x, layerWeight j * (good m j).indicator (productSq m) x) = _
    rw [integral_const_mul, integral_indicator (measurable_good m j)]
  rw [heq] at hmono
  exact hmono

/-- Rational lower bounds for the seven independent-product good events. -/
noncomputable def probabilityLower (j : Fin 7) : ℝ :=
  ![(83138 / 100000 : ℝ), 83071 / 100000, 82937 / 100000,
    82662 / 100000, 82094 / 100000, 80879 / 100000, 78083 / 100000] j

theorem good_probability_lower (j : Fin 7) :
    probabilityLower j ≤ (Measure.pi (fun _ : Fin 1180 => law)).real (good 1180 j) := by
  have hgap : (1180 : ℝ) * (109 / 127) < (1181 : ℝ) - upper j := by
    fin_cases j <;> norm_num [upper]
  have h := Maynard.Cantelli.product_good_probability_of_variance law (fun t : ℝ => t) law_memLp
    (109 / 127) (1174208 / 241935) ((1181 : ℝ) - upper j)
    law_mean (le_of_eq law_variance) 1180 hgap
  have hnum : probabilityLower j ≤
      ((1181 : ℝ) - upper j - (1180 : ℝ) * (109 / 127)) ^ 2 /
        ((1180 : ℝ) * (1174208 / 241935) +
          ((1181 : ℝ) - upper j - (1180 : ℝ) * (109 / 127)) ^ 2) := by
    fin_cases j <;> norm_num [probabilityLower, upper]
  exact hnum.trans h

/-- Each rational good-event probability gives a lower bound for the
corresponding Lebesgue product integral. -/
theorem good_product_integral_lower (j : Fin 7) :
    probabilityLower j * (127 / 320 : ℝ) ^ 1180 ≤
      ∫ x in good 1180 j, productSq 1180 x := by
  let z : ℝ := ∫ x in good 1180 j, productSq 1180 x
  have hprob : probabilityLower j ≤ (320 / 127 : ℝ) ^ 1180 * z := by
    have heq := product_law_real_eq 1180 (good 1180 j) (measurable_good 1180 j)
    change (Measure.pi (fun _ : Fin 1180 => law)).real (good 1180 j) =
      (320 / 127 : ℝ) ^ 1180 * z at heq
    rw [← heq]
    exact good_probability_lower j
  have hcancel : (127 / 320 : ℝ) ^ 1180 * (320 / 127 : ℝ) ^ 1180 = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    probabilityLower j * (127 / 320 : ℝ) ^ 1180 ≤
        (127 / 320 : ℝ) ^ 1180 * ((320 / 127 : ℝ) ^ 1180 * z) := by
      have h := mul_le_mul_of_nonneg_left hprob
        (show 0 ≤ (127 / 320 : ℝ) ^ 1180 by positivity)
      simpa only [mul_comm (probabilityLower j)] using h
    _ = z := by rw [← mul_assoc, hcancel, one_mul]

theorem J_lower :
    (248079 / 156250 : ℝ) * (127 / 320 : ℝ) ^ 1180 ≤ J 1180 := by
  have hnum : (∑ j : Fin 7, layerWeight j * probabilityLower j) =
      (248079 / 156250 : ℝ) := by
    norm_num [Fin.sum_univ_succ, layerWeight, probabilityLower]
  calc
    (248079 / 156250 : ℝ) * (127 / 320 : ℝ) ^ 1180 =
        (∑ j : Fin 7, layerWeight j * probabilityLower j) *
          (127 / 320 : ℝ) ^ 1180 := by rw [hnum]
    _ = ∑ j : Fin 7, layerWeight j *
          (probabilityLower j * (127 / 320 : ℝ) ^ 1180) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_assoc _ _ _
    _ ≤ ∑ j : Fin 7, layerWeight j * ∫ x in good 1180 j, productSq 1180 x := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (good_product_integral_lower j) (layerWeight_nonneg j)
    _ ≤ J 1180 := weighted_layers_le_J 1180

/-- Seven certified partial slices produce this score, strictly larger than
`1 / (1/4 - 1/50000)`. -/
theorem unscaled_score_lower :
    (7938528 / 1984375 : ℝ) ≤ J 1180 / I 1181 := by
  apply (le_div_iff₀ (I_pos 1181)).2
  have hr : 0 ≤ (7938528 / 1984375 : ℝ) := by norm_num
  have hp : (127 / 320 : ℝ) ^ 1181 =
      (127 / 320 : ℝ) * (127 / 320 : ℝ) ^ 1180 := by
    change (127 / 320 : ℝ) ^ (1180 + 1) = _
    rw [pow_succ, mul_comm]
  calc
    (7938528 / 1984375 : ℝ) * I 1181 ≤
        (7938528 / 1984375 : ℝ) * (127 / 320 : ℝ) ^ 1181 :=
      mul_le_mul_of_nonneg_left (I_le 1181) hr
    _ = (248079 / 156250 : ℝ) * (127 / 320 : ℝ) ^ 1180 := by
      rw [hp, ← mul_assoc]
      have heq : (7938528 / 1984375 : ℝ) * (127 / 320) = 248079 / 156250 := by
        norm_num
      rw [heq]
    _ ≤ J 1180 := J_lower

theorem step_score_lower :
    (7938528 / 1984375 : ℝ) ≤
      (∑ i : Fin 1181, unitSliceJ 1180 (F 1181) i) / unitMass 1181 (F 1181) := by
  have hi : unitMass 1181 (F 1181) = mass 1181 :=
    (mass_eq_integral_cube (k := 1181) (by norm_num)).symm
  have hj (i : Fin 1181) : unitSliceJ 1180 (F 1181) i = JAt 1180 i :=
    (JAt_eq_integral_cube 1180 i).symm
  simp_rw [hi, hj]
  rw [scaled_quotient_eq 1180]
  exact unscaled_score_lower

theorem step_mass_pos : 0 < unitMass 1181 (F 1181) := by
  rw [show unitMass 1181 (F 1181) = mass 1181 from
    (mass_eq_integral_cube (k := 1181) (by norm_num)).symm]
  exact mass_pos (by norm_num)

theorem step_detector_margin :
    unitMass 1181 (F 1181) < ((1 / 4 : ℝ) - 1 / 50000) *
      ∑ i : Fin 1181, unitSliceJ 1180 (F 1181) i := by
  have hraw : (7938528 / 1984375 : ℝ) * unitMass 1181 (F 1181) ≤
      ∑ i : Fin 1181, unitSliceJ 1180 (F 1181) i :=
    (le_div_iff₀ step_mass_pos).mp step_score_lower
  have hpos := step_mass_pos
  nlinarith

theorem eventually_smooth_detector_margin :
    ∀ᶠ n : ℕ in atTop,
      unitMass 1181 (smoothF n 1181) < ((1 / 4 : ℝ) - 1 / 50000) *
        ∑ i : Fin 1181, unitSliceJ 1180 (smoothF n 1181) i := by
  have hm := tendsto_unitMass_smooth (k := 1181) (by norm_num)
  have hs : Tendsto (fun n : ℕ => ∑ i : Fin 1181, unitSliceJ 1180 (smoothF n 1181) i)
      atTop (𝓝 (∑ i : Fin 1181, unitSliceJ 1180 (F 1181) i)) := by
    exact tendsto_finsetSum Finset.univ (fun i hi => tendsto_unitSliceJ_smooth 1180 i)
  exact hm.eventually_lt (hs.const_mul ((1 / 4 : ℝ) - 1 / 50000)) step_detector_margin

/-- A bounded continuous unit-simplex test with a strict 1,181-dimensional
Maynard detector margin. -/
theorem exists_detector_witness :
    ∃ F : (Fin 1181 → ℝ) →ᵇ ℝ,
      (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
      Function.support F ⊆ simplex 1181 ∧
      unitMass 1181 F < ((1 / 4 : ℝ) - 1 / 50000) *
        ∑ i : Fin 1181, unitSliceJ 1180 F i := by
  obtain ⟨n, hn⟩ := eventually_smooth_detector_margin.exists
  let f := smoothF n 1181
  have hnorm : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (smoothF_bounds n 1181 x).1]
    exact smoothF_le_one n 1181 x
  let G : (Fin 1181 → ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f
      (smoothF_contDiff n 1181 (⊤ : ℕ∞)).continuous 1 hnorm
  have hcoe : (⇑G : (Fin 1181 → ℝ) → ℝ) = f := rfl
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x
    rw [hcoe]
    exact ⟨(smoothF_bounds n 1181 x).1, smoothF_le_one n 1181 x⟩
  · rw [hcoe]
    exact support_smoothF_subset_simplex (by norm_num) n
  · simpa only [hcoe] using hn

#print axioms truncated_step_lower
#print axioms layerValue_le_truncated_sq
#print axioms weighted_layers_le_J
#print axioms good_probability_lower
#print axioms unscaled_score_lower
#print axioms exists_detector_witness

end Maynard.LayeredWitness
