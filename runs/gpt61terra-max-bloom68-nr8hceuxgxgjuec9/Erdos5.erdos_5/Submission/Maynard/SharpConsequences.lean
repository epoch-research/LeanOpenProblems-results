import Submission.Maynard.LocalDensity

/-!
# Local consequences of the 1,730-position consecutive-gap theorem

The verified short-window property yields a uniform lower measure bound on
every initial segment `[0,a]` of the constructed window.  An arithmetic-progression
argument also identifies one of finitely many explicit multiples of the
window as a consecutive normalized-gap limit.  The window itself is positive
but noncomputable; no numerical lower bound for it is claimed.
-/

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators ENNReal

namespace Maynard.SharpConsequences

open Maynard.LimitGeometry Maynard.LocalDensity Maynard.SharpConsecutive

/-- A local finite-difference property forces some one of the first `k-1`
positive multiples of `r` into the set, provided the entire arithmetic
progression fits in the permitted interval. -/
theorem some_small_multiple_mem_of_local {S : Set ℝ} {η : ℝ} {k : ℕ}
    (hlocal : LocalDifferenceProperty S η k) (r : ℝ) (hr : 0 < r)
    (hwidth : ((k - 1 : ℕ) : ℝ) * r ≤ η) :
    ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ (j : ℝ) * r ∈ S := by
  classical
  let f : ℕ → ℝ := fun n => (n : ℝ) * r
  let T := (Finset.range k).image f
  have hinj : Function.Injective f := by
    intro a b hab
    have heq : (a : ℝ) = (b : ℝ) := mul_right_cancel₀ (ne_of_gt hr) hab
    exact_mod_cast heq
  have hcard : T.card = k := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hbound : ∀ x ∈ T, 0 ≤ x ∧ x ≤ η := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hik : i ≤ k - 1 := by have := Finset.mem_range.mp hi; omega
    have hikR : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hik
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hr.le,
      (mul_le_mul_of_nonneg_right hikR hr.le).trans hwidth⟩
  obtain ⟨x, hx, y, hy, hxy, hdiff⟩ := hlocal T hcard hbound
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  have hijR : (i : ℝ) < j := (mul_lt_mul_iff_of_pos_right hr).mp hxy
  have hij : i < j := by exact_mod_cast hijR
  have hjk : j < k := Finset.mem_range.mp hj
  refine ⟨j - i, by omega, by omega, ?_⟩
  have heq : ((j - i : ℕ) : ℝ) * r = f j - f i := by
    dsimp [f]
    rw [Nat.cast_sub hij.le]
    ring
  rwa [heq]

/-- The measure of actual consecutive normalized-gap limits in every
initial segment `[0,a]` of the sharp window is at least `a/3458`. -/
theorem consecutive_gap_local_measure (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ sharpWindow) :
    a ≤ (3458 : ℝ) *
      (volume : Measure ℝ).real (Erdos5.limitPointSet ∩ Set.Icc 0 a) := by
  have h := local_difference_measure (S := Erdos5.limitPointSet) (η := a) (k := 1730)
    ha0 (by norm_num) Maynard.PintzReduction.zero_mem_limitPointSet
    (gap_local_differences a ha)
  norm_num at h ⊢
  exact h

/-- Each positive initial segment `[0,a]` of the sharp window contains
uncountably many limits of consecutive normalized prime gaps. -/
theorem consecutive_gap_local_uncountable (a : ℝ) (ha0 : 0 < a) (ha : a ≤ sharpWindow) :
    ¬ (Erdos5.limitPointSet ∩ Set.Icc 0 a).Countable := by
  intro hc
  have hz := hc.measure_zero (volume : Measure ℝ)
  have hmeasure := consecutive_gap_local_measure a ha0.le ha
  simp only [measureReal_def, hz, ENNReal.toReal_zero, mul_zero] at hmeasure
  linarith

/-- One of the first 1,729 positive multiples of `sharpWindow / 1729` is
an actual limit of normalized consecutive prime gaps. -/
theorem consecutive_gap_grid_point :
    ∃ j : ℕ, 1 ≤ j ∧ j < 1730 ∧
      (j : ℝ) * (sharpWindow / 1729) ∈ Erdos5.limitPointSet := by
  apply some_small_multiple_mem_of_local (gap_local_differences sharpWindow le_rfl)
    (sharpWindow / 1729) (by have := sharpWindow_pos; positivity)
  norm_num
  linarith

/-- In particular, an actual consecutive normalized-gap limit lies between
`sharpWindow / 1729` and `sharpWindow`, with a strictly increasing sequence
of indices in the specification's exact `log n` normalization. -/
theorem positive_limit_subsequence :
    ∃ C : ℝ, sharpWindow / 1729 ≤ C ∧ C ≤ sharpWindow ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 C) := by
  obtain ⟨j, hj, hjk, hmem⟩ := consecutive_gap_grid_point
  have hjlo : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjhi : (j : ℝ) ≤ 1729 := by exact_mod_cast (show j ≤ 1729 by omega)
  have hr : 0 < sharpWindow / 1729 := by have := sharpWindow_pos; positivity
  refine ⟨(j : ℝ) * (sharpWindow / 1729), ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hjlo) hr.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hjhi) hr.le]
  · change MapClusterPt ((j : ℝ) * (sharpWindow / 1729)) atTop Erdos5.normalizedGap at hmem
    obtain ⟨n, hn, hlim⟩ := hmem.tendsto_subseq
    exact ⟨n, hn, by simpa only [Function.comp_def] using hlim⟩

/-- A Pintz initial interval obtained directly from the 1,730-position
consecutive-gap property; its positive endpoint can be chosen inside the
sharp window but no numerical lower bound is asserted for that endpoint. -/
theorem initial_interval_within_sharpWindow :
    ∃ c : ℝ, 0 < c ∧ c ≤ sharpWindow ∧ Set.Icc 0 c ⊆ Erdos5.limitPointSet := by
  obtain ⟨c, hc, hsubset⟩ := initial_interval_of_local_differences
    Erdos5.limitPointSet isClosed_setOfPred_clusterPt
    Maynard.PintzReduction.zero_mem_limitPointSet sharpWindow_pos
    (gap_local_differences sharpWindow le_rfl)
  refine ⟨min c sharpWindow, lt_min hc sharpWindow_pos, min_le_right _ _, ?_⟩
  intro x hx
  exact hsubset ⟨hx.1, hx.2.trans (min_le_left _ _)⟩

/-- The same initial interval in the strictly increasing subsequence form. -/
theorem initial_subsequences_within_sharpWindow :
    ∃ c : ℝ, 0 < c ∧ c ≤ sharpWindow ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 C) := by
  obtain ⟨c, hc, hcw, hsubset⟩ := initial_interval_within_sharpWindow
  refine ⟨c, hc, hcw, ?_⟩
  intro C hC hCc
  have hcluster : MapClusterPt C atTop Erdos5.normalizedGap := hsubset ⟨hC, hCc⟩
  obtain ⟨n, hn, hlim⟩ := hcluster.tendsto_subseq
  exact ⟨n, hn, by simpa only [Function.comp_def] using hlim⟩

#print axioms some_small_multiple_mem_of_local
#print axioms consecutive_gap_local_measure
#print axioms consecutive_gap_local_uncountable
#print axioms consecutive_gap_grid_point
#print axioms positive_limit_subsequence
#print axioms initial_subsequences_within_sharpWindow

end Maynard.SharpConsequences
