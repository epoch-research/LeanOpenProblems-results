import Submission.Reduction

/-!
# Extracting a positive strictly decreasing null sequence

An infinite bounded set of real numbers contains an affine image of a positive,
strictly decreasing sequence tending to zero. The multiplier can be chosen to be
`1` or `-1`, and the translation is an accumulation point of the original set.
Only the multiplier is required to be nonzero; the translation may be zero.
-/

open Set Filter
open scoped Topology

namespace Erdos120Reduction

/-- At an accumulation point of a real set, there is a strictly monotone sequence
of points of the set approaching from one side. -/
theorem exists_strictMono_or_strictAnti_seq_tendsto_of_accPt
    {A : Set ℝ} {s : ℝ} (hs : AccPt s (𝓟 A)) :
    (∃ v : ℕ → ℝ, StrictMono v ∧ (∀ n, v n < s) ∧
      Tendsto v atTop (𝓝 s) ∧ ∀ n, v n ∈ A) ∨
    (∃ v : ℕ → ℝ, StrictAnti v ∧ (∀ n, s < v n) ∧
      Tendsto v atTop (𝓝 s) ∧ ∀ n, v n ∈ A) := by
  have hsplit : A \ {s} = (A ∩ Iio s) ∪ (A ∩ Ioi s) := by
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_union]
    constructor
    · rintro ⟨hx, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hgt⟩
    · rintro (⟨hx, hlt⟩ | ⟨hx, hgt⟩)
      · exact ⟨hx, ne_of_lt hlt⟩
      · exact ⟨hx, ne_of_gt hgt⟩
  have hclosure : s ∈ closure ((A ∩ Iio s) ∪ (A ∩ Ioi s)) := by
    rw [← hsplit]
    exact (accPt_principal_iff_clusterPt.mp hs).mem_closure
  rw [closure_union, mem_union] at hclosure
  rcases hclosure with hleft | hright
  · have hlub : IsLUB (A ∩ Iio s) s :=
      isLUB_of_mem_closure (fun _ hx => hx.2.le) hleft
    obtain ⟨v, hv, hvs, hlim, hvA⟩ :=
      hlub.exists_seq_strictMono_tendsto_of_notMem (by simp)
        (closure_nonempty_iff.mp ⟨s, hleft⟩)
    exact Or.inl ⟨v, hv, hvs, hlim, fun n => (hvA n).1⟩
  · have hglb : IsGLB (A ∩ Ioi s) s :=
      isGLB_of_mem_closure (fun _ hx => hx.2.le) hright
    obtain ⟨v, hv, hvs, hlim, hvA⟩ :=
      hglb.exists_seq_strictAnti_tendsto_of_notMem (by simp)
        (closure_nonempty_iff.mp ⟨s, hright⟩)
    exact Or.inr ⟨v, hv, hvs, hlim, fun n => (hvA n).1⟩

/-- Sign-normalize a one-sided sequence approaching a prescribed accumulation point.
The affine multiplier is nonzero and, more precisely, is `1` or `-1`. -/
theorem exists_affine_nullSeq_of_accPt
    {A : Set ℝ} {s : ℝ} (hs : AccPt s (𝓟 A)) :
    ∃ (r : ℝ) (u : ℕ → ℝ),
      r ≠ 0 ∧ (r = 1 ∨ r = -1) ∧ StrictAnti u ∧ (∀ n, 0 < u n) ∧
      Tendsto u atTop (𝓝 0) ∧ (fun x : ℝ => r * x + s) '' range u ⊆ A := by
  rcases exists_strictMono_or_strictAnti_seq_tendsto_of_accPt hs with
    ⟨v, hv, hvs, hlim, hvA⟩ | ⟨v, hv, hvs, hlim, hvA⟩
  · refine ⟨-1, fun n => s - v n, by norm_num, Or.inr rfl, ?_, ?_, ?_, ?_⟩
    · intro m n hmn
      exact sub_lt_sub_left (hv hmn) s
    · intro n
      exact sub_pos.mpr (hvs n)
    · simpa only [sub_self] using (tendsto_const_nhds (x := s)).sub hlim
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      simpa only [neg_one_mul, neg_sub, sub_add_cancel] using hvA n
  · refine ⟨1, fun n => v n - s, one_ne_zero, Or.inl rfl, ?_, ?_, ?_, ?_⟩
    · intro m n hmn
      exact sub_lt_sub_right (hv hmn) s
    · intro n
      exact sub_pos.mpr (hvs n)
    · simpa only [sub_self] using hlim.sub (tendsto_const_nhds (x := s))
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      simpa only [one_mul, sub_add_cancel] using hvA n

/-- Every infinite real set with an absolute bound contains an affine image of a
positive strictly decreasing null sequence. The translation is an accumulation
point of the set and the multiplier is `1` or `-1`. -/
theorem exists_affine_nullSeq_of_infinite_bounded
    {A : Set ℝ} (hA : A.Infinite)
    (hbounded : ∃ R : ℝ, ∀ x ∈ A, |x| ≤ R) :
    ∃ (r s : ℝ) (u : ℕ → ℝ),
      r ≠ 0 ∧ (r = 1 ∨ r = -1) ∧ AccPt s (𝓟 A) ∧
      StrictAnti u ∧ (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) ∧
      (fun x : ℝ => r * x + s) '' range u ⊆ A := by
  obtain ⟨R, hR⟩ := hbounded
  have hsub : A ⊆ Icc (-R) R := by
    intro x hx
    exact abs_le.mp (hR x hx)
  obtain ⟨s, _, hs⟩ := hA.exists_accPt_of_subset_isCompact isCompact_Icc hsub
  obtain ⟨r, u, hr, hsign, hu, hpos, hlim, himage⟩ := exists_affine_nullSeq_of_accPt hs
  exact ⟨r, s, u, hr, hsign, hs, hu, hpos, hlim, himage⟩

/-- The bornological boundedness version of
`exists_affine_nullSeq_of_infinite_bounded`. -/
theorem exists_affine_nullSeq_of_infinite_isBounded
    {A : Set ℝ} (hA : A.Infinite) (hbounded : Bornology.IsBounded A) :
    ∃ (r s : ℝ) (u : ℕ → ℝ),
      r ≠ 0 ∧ (r = 1 ∨ r = -1) ∧ AccPt s (𝓟 A) ∧
      StrictAnti u ∧ (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) ∧
      (fun x : ℝ => r * x + s) '' range u ⊆ A := by
  apply exists_affine_nullSeq_of_infinite_bounded hA
  simpa only [Real.norm_eq_abs] using hbounded.exists_norm_le

/-- The full avoidance assertion is equivalent to its restriction to positive,
strictly decreasing sequences tending to zero. This is a reduction, not an
assertion that either of the equivalent statements holds. -/
theorem all_infinite_iff_nullSeq :
    (∀ A : Set ℝ, A.Infinite → Avoidable A) ↔
      ∀ u : ℕ → ℝ, StrictAnti u → (∀ n, 0 < u n) →
        Tendsto u atTop (𝓝 0) → Avoidable (range u) := by
  constructor
  · intro h u hu _ _
    exact h (range u) (Set.infinite_range_of_injective hu.injective)
  · intro h A hA
    by_cases hbounded : Bornology.IsBounded A
    · obtain ⟨r, s, u, hr, _, _, hu, hpos, hlim, hsub⟩ :=
        exists_affine_nullSeq_of_infinite_isBounded hA hbounded
      exact of_subset hsub ((affine_image_iff r s hr).mpr (h u hu hpos hlim))
    · exact of_not_isBounded hbounded


end Erdos120Reduction
