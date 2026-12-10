import Submission.Basic
import Submission.ToursTurns
import Submission.ToursCycles
import Submission.ToursWords

/-! # An edge partition into closed tours with few circular descents -/

namespace EG

variable {V : Type*} [LinearOrder V]

/-- Project directed permutation cycles to vertex words. This keeps the
unordered edge multiset and counts the two-step decreases exactly. -/
private theorem tours_from_permutation {I : Type*} [Fintype I] (E : ES V)
    (p : Equiv.Perm I) (src : I → V) (edges : I ≃ ↥E)
    (he : ∀ i, (edges i).val = s(src i, src (p i))) (hn : ∀ i, p i ≠ i) :
    ∃ W : List (List V), ((W.flatMap ring).Perm E.toList) ∧ (∀ w ∈ W, w ≠ []) ∧
      (W.map desc).sum = (Finset.univ.filter (fun i => src (p (p i)) < src i)).card := by
  classical
  obtain ⟨C, hc, hl⟩ := Tours.cycle_lists p hn
  let edge (i : I) := (edges i).val
  have hedge : ((Finset.univ : Finset I).toList.map edge).Perm E.toList := by
    apply (List.perm_ext_iff_of_nodup (List.Nodup.map (Subtype.val_injective.comp edges.injective)
      (Finset.nodup_toList _)) E.nodup_toList).mpr
    intro x
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (edges i).property
    · intro hx
      obtain ⟨i, hi⟩ := edges.surjective ⟨x,hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  refine ⟨C.map (List.map src), ?_, ?_, ?_⟩
  · have hw : (C.map (List.map src)).flatMap ring = C.flatten.map edge := by
      rw [List.flatMap_map, List.map_flatten, ← List.flatMap_def]
      apply List.flatMap_congr
      intro l h
      rw [Tours.word_ring src p (hl l h).2]
      exact List.map_congr_left fun i _ => (he i).symm
    rw [hw]
    exact (hc.map edge).trans hedge
  · intro w hw
    obtain ⟨l, h, rfl⟩ := List.mem_map.mp hw
    exact mt List.map_eq_nil_iff.mp (hl l h).1
  · let bad (i : I) := decide (src (p (p i)) < src i)
    calc
      _ = (C.map (List.countP bad)).sum := by
        rw [List.map_map]
        exact congrArg List.sum (List.map_congr_left fun l h => Tours.word_desc src p (hl l h).2)
      _ = C.flatten.countP bad := List.countP_flatten.symm
      _ = (Finset.univ : Finset I).toList.countP bad := hc.countP_eq bad
      _ = _ := by
        simpa [bad] using ((Finset.nodup_toList (Finset.univ : Finset I)).card_eq_countP
          (P := fun i => src (p (p i)) < src i)).symm

/-- Every even graph on `U` has an edge partition into nonempty circular
vertex words with at most one descent per vertex in total. -/
theorem low_desc_tours (U : Finset V) (E : ES V) (hG : Good U E)
    (heven : ∀ v, Even (deg E v)) :
    ∃ W : List (List V), ((W.flatMap ring).Perm E.toList) ∧ (∀ w ∈ W, w ≠ []) ∧
      (W.map desc).sum ≤ U.card := by
  obtain ⟨k, p, edges, he, hle⟩ := Tours.transition_system hG heven
  let src (i : Tours.Port k) := i.1.val
  have hn (i : Tours.Port k) : p i ≠ i := by
    have hm : s(src i, src (p i)) ∈ E := (he i) ▸ (edges i).property
    exact fun h => (hG _ _ hm).1 (congrArg src h).symm
  obtain ⟨W, hW, hne, hd⟩ := tours_from_permutation E p src edges he hn
  exact ⟨W, hW, hne, hd.le.trans hle⟩

end EG
