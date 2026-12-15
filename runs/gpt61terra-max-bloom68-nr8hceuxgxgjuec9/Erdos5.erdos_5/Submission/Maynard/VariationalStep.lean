import Mathlib

/-!
# A seven-step one-dimensional Maynard test profile

The profile `g` is supported on `[0,127/5]` and equals `2⁻ʲ` on the seven
successive half-open intervals `((2ʲ-1)/5,(2ʲ⁺¹-1)/5]`, `j=0,…,6`.
This file proves its exact one-dimensional mass, squared mass, and first
squared-mass moment.  The unrestricted one-dimensional ratio is greater
than four, and the squared-mass center of gravity is less than one.

This is *not* by itself a proof that Maynard's simplex variational constant
`M_k` exceeds four: the high-dimensional concentration and slicing steps
must still be established.
-/

open Finset Set MeasureTheory Real
open scoped Topology BigOperators

namespace Maynard.VariationalStep

noncomputable def lower (j : Fin 7) : ℝ := (((2 ^ j.val : ℕ) : ℝ) - 1) / 5
noncomputable def upper (j : Fin 7) : ℝ := (((2 ^ (j.val + 1) : ℕ) : ℝ) - 1) / 5
noncomputable def amplitude (j : Fin 7) : ℝ := (2 : ℝ) ^ (-((j.val : ℝ)))
noncomputable def block (j : Fin 7) : Set ℝ := Set.Ioc (lower j) (upper j)

/-- The explicit piecewise constant profile. -/
noncomputable def g (t : ℝ) : ℝ :=
  ∑ j : Fin 7, (block j).indicator (fun _ => amplitude j) t

theorem lower_le_upper (j : Fin 7) : lower j ≤ upper j := by
  fin_cases j <;> norm_num [lower, upper]

theorem amplitude_nonneg (j : Fin 7) : 0 ≤ amplitude j := by
  unfold amplitude
  exact (Real.rpow_pos_of_pos (by norm_num) _).le

theorem blocks_disjoint (i j : Fin 7) (hij : i ≠ j) : Disjoint (block i) (block j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  fin_cases i <;> fin_cases j <;>
    norm_num [block, lower, upper, Set.mem_Ioc] at * <;> linarith

theorem block_within (j : Fin 7) : block j ⊆ Set.Ioc 0 (127 / 5 : ℝ) := by
  intro x hx
  fin_cases j <;> norm_num [block, lower, upper, Set.mem_Ioc] at hx ⊢ <;>
    constructor <;> linarith [hx.1, hx.2]

theorem g_nonneg (t : ℝ) : 0 ≤ g t := by
  unfold g
  apply Finset.sum_nonneg
  intro j hj
  by_cases ht : t ∈ block j
  · simpa [Set.indicator_of_mem ht] using amplitude_nonneg j
  · simp [Set.indicator_of_notMem ht]

theorem g_zero_of_not_mem (t : ℝ) (ht : t ∉ Set.Ioc 0 (127 / 5 : ℝ)) : g t = 0 := by
  unfold g
  apply Finset.sum_eq_zero
  intro j hj
  have hnot : t ∉ block j := fun hm => ht (block_within j hm)
  simp [Set.indicator_of_notMem hnot]

/-- Squaring the profile simply squares the unique active block value. -/
theorem g_sq (t : ℝ) : g t ^ 2 =
    ∑ j : Fin 7, (block j).indicator (fun _ => (amplitude j) ^ 2) t := by
  classical
  by_cases ht : ∃ i : Fin 7, t ∈ block i
  · obtain ⟨i, hi⟩ := ht
    have hnot (j : Fin 7) (hj : j ≠ i) : t ∉ block j := by
      intro htj
      exact Set.disjoint_left.mp (blocks_disjoint j i hj) htj hi
    have hs₁ : g t = amplitude i := by
      unfold g
      rw [Finset.sum_eq_single i]
      · simp [Set.indicator_of_mem hi]
      · intro j hj hji
        simp [Set.indicator_of_notMem (hnot j hji)]
      · simp
    have hs₂ : (∑ j : Fin 7, (block j).indicator (fun _ => (amplitude j) ^ 2) t) =
        (amplitude i) ^ 2 := by
      rw [Finset.sum_eq_single i]
      · simp [Set.indicator_of_mem hi]
      · intro j hj hji
        simp [Set.indicator_of_notMem (hnot j hji)]
      · simp
    rw [hs₁, hs₂]
  · have hnot (j : Fin 7) : t ∉ block j := by
      intro h
      exact ht ⟨j, h⟩
    have hs₁ : g t = 0 := by
      unfold g
      apply Finset.sum_eq_zero
      intro j hj
      simp [Set.indicator_of_notMem (hnot j)]
    rw [hs₁]
    symm
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num]
    apply Finset.sum_eq_zero
    intro j hj
    simp [Set.indicator_of_notMem (hnot j)]

/-- Each constant interval piece is absolutely integrable. -/
theorem integrable_block_const (j : Fin 7) (c : ℝ) :
    Integrable ((block j).indicator (fun _ => c)) := by
  apply (integrable_indicator_iff (s := block j) measurableSet_Ioc).2
  refine integrableOn_const ?_ (by finiteness)
  rw [block, Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

/-- The exact integral of one constant interval piece. -/
theorem integral_block_const (j : Fin 7) (c : ℝ) :
    (∫ t : ℝ, (block j).indicator (fun _ => c) t) = (upper j - lower j) * c := by
  have hmeas : MeasurableSet (block j) := measurableSet_Ioc
  rw [integral_indicator_const c hmeas, measureReal_def, block, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lower_le_upper j))]
  rfl

/-- The exact integral of `t` times a constant interval piece. -/
theorem integral_block_linear (j : Fin 7) (c : ℝ) :
    (∫ t : ℝ, (block j).indicator (fun t => t * c) t) =
      ((upper j) ^ 2 - (lower j) ^ 2) / 2 * c := by
  have hmeas : MeasurableSet (block j) := measurableSet_Ioc
  rw [integral_indicator hmeas]
  change (∫ t in Set.Ioc (lower j) (upper j), t * c) = _
  rw [← intervalIntegral.integral_of_le (lower_le_upper j),
    intervalIntegral.integral_mul_const, integral_id]

theorem integrable_g : Integrable g := by
  unfold g
  exact integrable_finsetSum Finset.univ (fun j hj => integrable_block_const j (amplitude j))

/-- First profile integral. -/
theorem integral_g : (∫ t : ℝ, g t) = 7 / 5 := by
  unfold g
  rw [integral_finsetSum Finset.univ (fun j hj => integrable_block_const j (amplitude j))]
  simp_rw [integral_block_const]
  norm_num [Fin.sum_univ_succ, lower, upper, amplitude, Real.rpow_neg, Real.rpow_natCast]

/-- The squared profile is integrable. -/
theorem integrable_g_sq : Integrable (fun t => g t ^ 2) := by
  simp_rw [g_sq]
  exact integrable_finsetSum Finset.univ (fun j hj => integrable_block_const j (amplitude j ^ 2))

/-- Squared profile mass. -/
theorem integral_g_sq : (∫ t : ℝ, g t ^ 2) = 127 / 320 := by
  simp_rw [g_sq]
  rw [integral_finsetSum Finset.univ (fun j hj => integrable_block_const j (amplitude j ^ 2))]
  simp_rw [integral_block_const]
  norm_num [Fin.sum_univ_succ, lower, upper, amplitude, Real.rpow_neg, Real.rpow_natCast]

/-- First moment of the squared profile. -/
theorem integral_t_mul_g_sq : (∫ t : ℝ, t * g t ^ 2) = 109 / 320 := by
  have heq (t : ℝ) : t * g t ^ 2 =
      ∑ j : Fin 7, (block j).indicator (fun x => x * (amplitude j) ^ 2) t := by
    rw [g_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases ht : t ∈ block j <;> simp [ht]
  simp_rw [heq]
  rw [integral_finsetSum Finset.univ]
  · simp_rw [integral_block_linear]
    norm_num [Fin.sum_univ_succ, lower, upper, amplitude, Real.rpow_neg, Real.rpow_natCast]
  · intro j hj
    apply (integrable_indicator_iff (s := block j) measurableSet_Ioc).2
    exact (continuous_id.mul continuous_const).integrableOn_Ioc

/-- The unrestricted one-dimensional score is strictly larger than four,
while the squared-mass center of gravity lies strictly below one. -/
theorem exact_profile_scores :
    (∫ t : ℝ, g t) ^ 2 / (∫ t : ℝ, g t ^ 2) = 3136 / 635 ∧
      (∫ t : ℝ, t * g t ^ 2) / (∫ t : ℝ, g t ^ 2) = 109 / 127 ∧
      (4 : ℝ) < (∫ t : ℝ, g t) ^ 2 / (∫ t : ℝ, g t ^ 2) ∧
      (∫ t : ℝ, t * g t ^ 2) / (∫ t : ℝ, g t ^ 2) < 1 := by
  rw [integral_g, integral_g_sq, integral_t_mul_g_sq]
  norm_num

#print axioms blocks_disjoint
#print axioms g_sq
#print axioms integral_g
#print axioms integral_g_sq
#print axioms integral_t_mul_g_sq
#print axioms exact_profile_scores

end Maynard.VariationalStep
