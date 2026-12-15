import Mathlib
import Submission.Spec

/-!
Unconditional, axiom-auditable lemmas about the *definition* in `Spec.lean`.
The proof terms do not use either of the unproved declarations in that file.
-/

open Set MeasureTheory

namespace Erdos120

/-- Avoiding a subset suffices to avoid the whole pattern. -/
theorem for_mono {A B : Set ℝ} (hAB : A ⊆ B) (hA : Erdos120For A) : Erdos120For B := by
  obtain ⟨E, hE, hpos, havoid⟩ := hA
  refine ⟨E, hE, hpos, ?_⟩
  intro a b ha hB
  exact havoid a b ha ((image_mono hAB).trans hB)


/-- Positive-measure witnesses can be taken compact. -/
theorem for_iff_compact (A : Set ℝ) : Erdos120For A ↔
    ∃ E : Set ℝ, IsCompact E ∧ 0 < volume E ∧
      ∀ a b : ℝ, a ≠ 0 → ¬ (fun x => a * x + b) '' A ⊆ E := by
  constructor
  · rintro ⟨E, hE, hpos, havoid⟩
    obtain ⟨K, hKE, hK, hKpos⟩ := hE.exists_lt_isCompact hpos
    exact ⟨K, hK, hKpos, fun a b ha hsub => havoid a b ha (hsub.trans hKE)⟩
  · rintro ⟨K, hK, hpos, havoid⟩
    exact ⟨K, hK.measurableSet, hpos, havoid⟩

/-- Rescaling and translating the pattern does not change avoidability. -/
theorem for_affine_image_iff (A : Set ℝ) {u v : ℝ} (hu : u ≠ 0) :
    Erdos120For ((fun x => u * x + v) '' A) ↔ Erdos120For A := by
  constructor
  · rintro ⟨E, hE, hpos, havoid⟩
    refine ⟨E, hE, hpos, ?_⟩
    intro a b ha hsub
    apply havoid (a / u) (b - (a / u) * v) (div_ne_zero ha hu)
    have heq : (fun x => (a / u) * x + (b - (a / u) * v)) ''
        ((fun x => u * x + v) '' A) = (fun x => a * x + b) '' A := by
      rw [image_image]
      congr 1
      funext x
      field_simp
      ring
    rw [heq]
    exact hsub
  · rintro ⟨E, hE, hpos, havoid⟩
    refine ⟨E, hE, hpos, ?_⟩
    intro a b ha hsub
    apply havoid (a * u) (a * v + b) (mul_ne_zero ha hu)
    have heq : (fun x => a * x + b) '' ((fun x => u * x + v) '' A) =
        (fun x => (a * u) * x + (a * v + b)) '' A := by
      rw [image_image]
      congr 1
      funext x
      ring
    rw [← heq]
    exact hsub

/-- A compact witness is enough, and taking the pattern's closure does not
change whether an avoiding witness exists. -/
theorem for_closure_iff (A : Set ℝ) : Erdos120For (closure A) ↔ Erdos120For A := by
  constructor
  · intro h
    obtain ⟨E, hE, hpos, havoid⟩ := h
    obtain ⟨K, hKE, hK, hKpos⟩ := hE.exists_lt_isCompact hpos
    refine ⟨K, hK.measurableSet, hKpos, ?_⟩
    intro a b ha hA
    apply havoid a b ha
    have hf : Continuous (fun x : ℝ => a * x + b) := by fun_prop
    exact (image_closure_subset_closure_image hf).trans
      ((closure_minimal hA hK.isClosed).trans hKE)
  · exact for_mono subset_closure

/-- Every unbounded pattern is avoided by `[0,1]`. -/
theorem for_unbounded {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) : Erdos120For A := by
  refine ⟨Icc 0 1, measurableSet_Icc, ?_, ?_⟩
  · rw [Real.volume_Icc]
    norm_num
  · intro a b ha hsub
    apply hA
    have hcont : Continuous (fun y : ℝ => (y - b) / a) := by fun_prop
    have hbound : Bornology.IsBounded ((fun y : ℝ => (y - b) / a) '' Icc 0 1) :=
      (isCompact_Icc.image hcont).isBounded
    apply hbound.subset
    intro x hx
    refine ⟨a * x + b, hsub (mem_image_of_mem _ hx), ?_⟩
    field_simp
    ring

/-- A compact, positive-measure subset of `[0,1]` with empty interior.
This is obtained by covering the rationals with a small open set. -/
theorem exists_compact_positive_empty_interior :
    ∃ K : Set ℝ, IsCompact K ∧ 0 < volume K ∧ interior K = ∅ := by
  let R : Set ℝ := range (fun q : ℚ => (q : ℝ))
  have hR : volume R = 0 := (countable_range _).measure_zero volume
  obtain ⟨U, hRU, hUopen, hUmeasure⟩ :=
    R.exists_isOpen_lt_of_lt (μ := volume) (1 / 2) (by rw [hR]; norm_num)
  let K : Set ℝ := Icc 0 1 \ U
  have hK : IsCompact K := isCompact_Icc.diff hUopen
  have hdense : Dense U := Dense.mono hRU Rat.denseRange_cast
  have hinterU : interior Uᶜ = ∅ := by simp [interior_compl, hdense.closure_eq]
  have hinterK : interior K = ∅ := by
    have hsub : K ⊆ Uᶜ := fun _ hx => hx.2
    apply subset_empty_iff.mp
    exact (interior_mono hsub).trans_eq hinterU
  have hI : volume (Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; norm_num
  have hless : volume U < volume (Icc (0 : ℝ) 1) := by
    rw [hI]
    exact lt_trans hUmeasure (by norm_num)
  have hpos : 0 < volume K :=
    lt_of_lt_of_le (tsub_pos_iff_lt.mpr hless) le_measure_sdiff
  exact ⟨K, hK, hpos, hinterK⟩

/-- Every pattern whose closure has nonempty interior is non-universal. -/
theorem for_somewhere_dense {A : Set ℝ}
    (hA : (interior (closure A)).Nonempty) : Erdos120For A := by
  obtain ⟨K, hK, hKpos, hKinter⟩ := exists_compact_positive_empty_interior
  refine ⟨K, hK.measurableSet, hKpos, ?_⟩
  intro a b ha hsub
  have hf : Continuous (fun x : ℝ => a * x + b) := by fun_prop
  have hcl : (fun x : ℝ => a * x + b) '' closure A ⊆ K :=
    (image_closure_subset_closure_image hf).trans (closure_minimal hsub hK.isClosed)
  let f := (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)
  have hfopen : IsOpenMap (fun x : ℝ => a * x + b) := f.isOpenMap
  have himopen : IsOpen ((fun x : ℝ => a * x + b) '' interior (closure A)) :=
    hfopen _ isOpen_interior
  have himsub : (fun x : ℝ => a * x + b) '' interior (closure A) ⊆ K :=
    (image_mono interior_subset).trans hcl
  obtain ⟨x, hx⟩ := hA
  have himem : a * x + b ∈ interior K :=
    interior_maximal himsub himopen (mem_image_of_mem _ hx)
  simp [hKinter] at himem

/-- Any universal pattern must be bounded and nowhere dense. -/
theorem candidate_bounded_nowhere_dense {A : Set ℝ} (h : ¬ Erdos120For A) :
    Bornology.IsBounded A ∧ IsNowhereDense A := by
  constructor
  · by_contra hb
    exact h (for_unbounded hb)
  · unfold IsNowhereDense
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hne
    exact h (for_somewhere_dense hne)

/-- The exact negation of Erdős 120 would have a bounded nowhere-dense
infinite counterexample. This does not assert that such a counterexample exists. -/
theorem disproof_requires_bounded_nowhere_dense
    (h : ¬ (∀ A : Set ℝ, A.Infinite → Erdos120For A)) :
    ∃ A : Set ℝ, A.Infinite ∧ Bornology.IsBounded A ∧ IsNowhereDense A ∧
      ¬ Erdos120For A := by
  push Not at h
  obtain ⟨A, hA, hnot⟩ := h
  obtain ⟨hb, hnd⟩ := candidate_bounded_nowhere_dense hnot
  exact ⟨A, hA, hb, hnd, hnot⟩


#print axioms for_mono
#print axioms for_iff_compact
#print axioms for_affine_image_iff
#print axioms for_closure_iff
#print axioms for_unbounded
#print axioms exists_compact_positive_empty_interior
#print axioms for_somewhere_dense
#print axioms candidate_bounded_nowhere_dense
#print axioms disproof_requires_bounded_nowhere_dense

end Erdos120
