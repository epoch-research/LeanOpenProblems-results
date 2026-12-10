import Submission.BipInterface
import Submission.BSCyclic
import Submission.BSSimple

/-! Splitting edge-simple bipartite words into simple cycles within the descent budget. -/
namespace EG184
namespace BS

/-- Keep one unit of slack per nonempty word: a cut costs at most one
additional descent, but yields two smaller words each carrying this slack. -/
private theorem wordBudget {A : Finset ℕ} (w : List ℕ) (hw : w ≠ [])
    (he : (cyclicEdges w).Nodup) (hb : BipOn A (cyclicEdges w).toFinset) :
    ∃ j, Cost (cyclicEdges w).toFinset j ∧ j + 1 ≤ desc w := by
  induction w using (measure (List.length (α := ℕ))).wf.induction with
  | h w ih =>
    by_cases hs : w.Nodup
    · have hl := three_le_length hw he hb
      refine ⟨1, ?_, two_le_desc hs hl hb⟩
      rw [edges_eq_ce]
      exact Cost.cycle w hs hl
    · obtain ⟨k, x, a, b, hcut⟩ := rotate_to_cut hs
      have hE : (cyclicEdges w).rotate k = cyclicEdges (x :: a) ++ cyclicEdges (x :: b) := by
        rw [← edges_rotate, hcut, edges_cut]
      have hnd : (cyclicEdges (x :: a) ++ cyclicEdges (x :: b)).Nodup := by
        rw [← hE, List.nodup_rotate]; exact he
      have hunion : (cyclicEdges w).toFinset =
          (cyclicEdges (x :: a)).toFinset ∪ (cyclicEdges (x :: b)).toFinset := by
        rw [← List.toFinset_append, ← hE]
        ext; simp
      rw [hunion] at hb ⊢
      have ha : BipOn A (cyclicEdges (x :: a)).toFinset := hb.mono Finset.subset_union_left
      have hb' : BipOn A (cyclicEdges (x :: b)).toFinset := hb.mono Finset.subset_union_right
      have hlen := congrArg List.length hcut
      simp only [List.length_rotate, List.length_append, List.length_cons] at hlen
      obtain ⟨j, hj, hdj⟩ := ih (x :: a) (show (x :: a).length < w.length by simp; omega)
        (List.cons_ne_nil _ _) hnd.of_append_left ha
      obtain ⟨l, hl, hdl⟩ := ih (x :: b) (show (x :: b).length < w.length by simp; omega)
        (List.cons_ne_nil _ _) hnd.of_append_right hb'
      have hsum : desc (x :: a) + desc (x :: b) ≤ desc w + 1 := by
        rw [← desc_rotate w k, hcut]
        obtain ⟨u, a, rfl⟩ := List.exists_cons_of_ne_nil (tail_ne_nil ha)
        obtain ⟨v, b, rfl⟩ := List.exists_cons_of_ne_nil (tail_ne_nil hb')
        exact desc_cut x u v a b
      exact ⟨j + l, Cost.union (List.disjoint_toFinset_iff_disjoint.mpr hnd.disjoint) hj hl,
        by omega⟩

private theorem wordCost {A : Finset ℕ} (w : List ℕ) (he : (cyclicEdges w).Nodup)
    (hb : BipOn A (cyclicEdges w).toFinset) : Cost (cyclicEdges w).toFinset (desc w) := by
  rcases eq_or_ne w [] with rfl | hw
  · exact Cost.empty
  · obtain ⟨j, hj, hbound⟩ := wordBudget w hw he hb
    exact hj.mono (by omega)

end BS

theorem bipSplit : BipSplit := by
  intro A W he hb
  change BS.BipOn A (W.flatMap cyclicEdges).toFinset at hb
  induction W with
  | nil => exact Cost.empty
  | cons w W ih =>
    simp only [List.flatMap_cons] at he
    simp only [List.flatMap_cons, List.toFinset_append] at hb ⊢
    exact Cost.union (List.disjoint_toFinset_iff_disjoint.mpr he.disjoint)
      (BS.wordCost w he.of_append_left (hb.mono Finset.subset_union_left))
      (ih he.of_append_right (hb.mono Finset.subset_union_right))

end EG184
