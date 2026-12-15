import Mathlib
import Submission.RegPalette

/-!
A stage consists of five measurable palettes covering a.e. (not assumed
disjoint), with disjoint open patches chosen inside them. Only the patches
must grow monotonically. If we wish to enlarge patch `i`, we keep the part
of palette `i` that cannot be reassigned, including its old patch, and copy
all remaining points to other palettes that can take them. This avoids any
need to construct maximal palettes.
-/

open MeasureTheory Set

noncomputable section
namespace HN.Regular

structure Stage where
  E : Fin 5 → Set ℂ
  O : Fin 5 → Set ℂ
  measurable : ∀ i, MeasurableSet (E i)
  covers : ∀ᵐ x ∂volume, ∃ i, x ∈ E i
  apart : ∀ i, Apart (E i) (E i)
  opened : ∀ i, IsOpen (O i)
  included : ∀ i, O i ⊆ E i
  disjoint : ∀ i j, i ≠ j → Disjoint (O i) (O j)

namespace Stage

variable (s : Stage)

lemma proper (i : Fin 5) {x y : ℂ} (hx : x ∈ s.O i) (hy : y ∈ s.O i) : dist x y ≠ 1 :=
  ((s.apart i).mono (s.included i) (s.included i)).no_unit (s.opened i) hx hy

/-- Keep points in the old patch of `i` and points that hit every other color. -/
private def keep (i : Fin 5) : Set ℂ := forced (fun _ ↦ s.O i) s.E i

private lemma measurable_keep (i : Fin 5) : MeasurableSet (s.keep i) :=
  measurable_forced (fun _ ↦ s.opened i) s.measurable i

private lemma keep_ae (i : Fin 5) : ∀ᵐ x ∂volume, x ∈ s.keep i → x ∈ s.E i := by
  have ha : ∀ᵐ x ∂volume, ∀ j, x ∈ s.E j → x ∉ hit (s.E j) :=
    ae_all_iff.mpr fun j ↦ (apart_iff (s.measurable j) (s.measurable j)).mp (s.apart j)
  filter_upwards [s.covers, ha] with x hx ha'
  intro hk
  obtain ⟨j, hj⟩ := hx
  by_cases h : j = i
  · exact h ▸ hj
  · exact s.included i ((hk j h).resolve_right (ha' j hj))

private def safe (i : Fin 5) : Set ℂ := (hit (s.keep i))ᶜ

private lemma closed_safe (i : Fin 5) : IsClosed (s.safe i) :=
  (isOpen_hit_forced (fun _ ↦ s.opened i) s.measurable i).isClosed_compl

/- Every color is safe almost everywhere on its own palette. The finite
closed cover thus obtained almost everywhere is actually a cover. -/
private lemma safe_covers : (⋃ i, s.safe i) = univ := by
  have h : ∀ᵐ x ∂volume, ∀ i, x ∈ s.E i → x ∈ s.safe i := by
    refine ae_all_iff.mpr fun i ↦ ?_
    exact (apart_iff (s.measurable i) (s.measurable_keep i)).mp
      ((s.apart i).mono_ae_right (s.keep_ae i))
  have hd : Dense (⋃ i, s.safe i) := by
    apply Measure.dense_of_ae (μ := volume) (p := fun x ↦ x ∈ ⋃ i, s.safe i)
    filter_upwards [s.covers, h] with x hx h'
    obtain ⟨i, hi⟩ := hx
    exact mem_iUnion.mpr ⟨i, h' i hi⟩
  exact (isClosed_iUnion_of_finite s.closed_safe).closure_eq.symm.trans hd.closure_eq

private lemma exists_patch {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ (i : Fin 5) (U : Set ℂ), IsOpen U ∧ U.Nonempty ∧ U ⊆ V ∧ U ⊆ s.safe i ∧ Apart U U := by
  have hd := dense_iUnion_interior_of_closed s.closed_safe s.safe_covers
  obtain ⟨x, hxV, hx⟩ := hd.inter_open_nonempty _ hV hne
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  refine ⟨i, (V ∩ interior (s.safe i)) ∩ Metric.ball x (1/2),
    (hV.inter isOpen_interior).inter Metric.isOpen_ball,
    ⟨x, ⟨hxV, hi⟩, Metric.mem_ball_self (by norm_num)⟩, fun _ h ↦ h.1.1,
    fun _ h ↦ interior_subset h.1.2, apart_of_small ?_⟩
  rintro y ⟨_, hy⟩ z ⟨_, hz⟩
  linarith [Metric.mem_ball.mp hy, Metric.mem_ball.mp hz, dist_triangle_right y z x]

/-- Replace palette `i` by the new patch and the forced part; every other
palette takes all points of the old `i`-palette which do not hit it. -/
private def repaint (i : Fin 5) (U : Set ℂ) (j : Fin 5) : Set ℂ :=
  if j = i then U ∪ s.keep i else s.E j ∪ (s.E i \ hit (s.E j))

private lemma measurable_repaint (i : Fin 5) {U : Set ℂ} (hU : IsOpen U) (j : Fin 5) :
    MeasurableSet (s.repaint i U j) := by
  unfold repaint
  split
  · exact hU.measurableSet.union (s.measurable_keep i)
  · exact (s.measurable j).union ((s.measurable i).diff (measurable_hit (s.measurable j)))

private lemma repaint_apart (i : Fin 5) {U : Set ℂ} (hU : IsOpen U) (ha : Apart U U)
    (hu : U ⊆ s.safe i) (j : Fin 5) : Apart (s.repaint i U j) (s.repaint i U j) := by
  unfold repaint
  split
  · have h := (s.apart i).mono_ae_right (s.keep_ae i)
    refine ha.union (h.symm.mono_ae_right (s.keep_ae i)) ?_
    exact (apart_iff hU.measurableSet (s.measurable_keep i)).mpr
      (ae_of_all _ fun _ hx ↦ hu hx)
  · exact (s.apart j).enlarge (s.apart i) (s.measurable j) (s.measurable i)

private lemma repaint_covers (i : Fin 5) (U : Set ℂ) :
    ∀ᵐ x ∂volume, ∃ j, x ∈ s.repaint i U j := by
  filter_upwards [s.covers] with x hx
  obtain ⟨j, hj⟩ := hx
  by_cases hji : j = i
  · subst j
    by_cases hk : x ∈ s.keep i
    · refine ⟨i, ?_⟩
      rw [repaint, if_pos rfl]
      exact Or.inr hk
    change ¬ ∀ j, j ≠ i → x ∈ s.O i ∨ x ∈ hit (s.E j) at hk
    push Not at hk
    obtain ⟨k, hki, _, hkh⟩ := hk
    refine ⟨k, ?_⟩
    rw [repaint, if_neg hki]
    exact Or.inr ⟨hj, hkh⟩
  · refine ⟨j, ?_⟩
    rw [repaint, if_neg hji]
    exact Or.inl hj

/-- Extend the frozen patches to meet any prescribed nonempty open set. -/
lemma progress {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ t : Stage, s.O ≤ t.O ∧ (V ∩ ⋃ i, t.O i).Nonempty := by
  by_cases h : (V ∩ ⋃ i, s.O i).Nonempty
  · exact ⟨s, le_rfl, h⟩
  obtain ⟨i, U, hU, hneU, hUV, hsafe, ha⟩ := s.exists_patch hV hne
  have hd (j : Fin 5) : Disjoint U (s.O j) := by
    refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
    exact h ⟨x, hUV hx, mem_iUnion.mpr ⟨j, hx'⟩⟩
  let O' (j : Fin 5) := if j = i then U ∪ s.O i else s.O j
  let t : Stage := {
    E := s.repaint i U
    O := O'
    measurable := s.measurable_repaint i hU
    covers := s.repaint_covers i U
    apart := s.repaint_apart i hU ha hsafe
    opened := by
      intro j
      unfold O'
      split
      · exact hU.union (s.opened i)
      · exact s.opened j
    included := by
      intro j
      unfold O' repaint
      split
      · exact union_subset_union_right _ fun _ hx _ _ ↦ Or.inl hx
      · exact (s.included j).trans subset_union_left
    disjoint := by
      intro j k hjk
      by_cases hji : j = i
      · subst j
        simp only [O', if_pos rfl, if_neg hjk.symm]
        exact disjoint_union_left.mpr ⟨hd k, s.disjoint i k hjk⟩
      by_cases hki : k = i
      · subst k
        simp only [O', if_pos rfl, if_neg hji]
        exact disjoint_union_right.mpr ⟨(hd j).symm, s.disjoint j i hjk⟩
      simp only [O', if_neg hji, if_neg hki]
      exact s.disjoint j k hjk
  }
  refine ⟨t, ?_, ?_⟩
  · intro j
    change s.O j ⊆ O' j
    unfold O'
    split
    · subst j; exact subset_union_right
    · exact Subset.rfl
  · obtain ⟨x, hx⟩ := hneU
    refine ⟨x, hUV hx, mem_iUnion.mpr ⟨i, ?_⟩⟩
    change x ∈ O' i
    simp only [O', if_pos rfl]
    exact Or.inl hx

end Stage
end HN.Regular
