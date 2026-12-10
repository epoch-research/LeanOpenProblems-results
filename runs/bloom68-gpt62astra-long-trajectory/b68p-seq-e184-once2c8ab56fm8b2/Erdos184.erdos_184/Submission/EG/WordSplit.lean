import Submission.EG.Traces
import Submission.EG.WordSplitSimple

/-! Pack edge-disjoint cyclic traces by cutting at repeated vertices. -/

namespace EG
namespace WordSplit

/-- Reserve one unit of the descent budget. After a cut, the two reserves pay
for the possible extra descent and still leave one reserve for the parent. -/
private theorem pack_one {W A : Finset ℕ} {E : Edges} (hE : On W E) (hb : Crosses A E)
    (l : List ℕ) (he : ∀ e ∈ cEdges l, e ∈ E) (hn : (cEdges l).Nodup) (hl : l ≠ []) :
    ∃ k, Packed (cEdges l).toFinset k ∧ k + 1 ≤ cDesc l := by
  by_cases hd : l.Nodup
  · have hb' : Crosses A (cEdges l).toFinset := fun e h => hb e (he e (List.mem_toFinset.mp h))
    obtain ⟨hp, hdesc⟩ := simple hb' hn hd hl
    exact ⟨1, .piece hp, hdesc⟩
  · obtain ⟨s, t, hs, ht, hsl, htl, hp, hdesc⟩ := cut hd fun e h => (hE e (he e h)).2.2
    obtain ⟨hns, hnt, hdis⟩ := List.nodup_append'.mp (hp.nodup_iff.mpr hn)
    have es : ∀ e ∈ cEdges s, e ∈ E := fun e h => he e (hp.mem_iff.mp (List.mem_append_left _ h))
    have et : ∀ e ∈ cEdges t, e ∈ E := fun e h => he e (hp.mem_iff.mp (List.mem_append_right _ h))
    obtain ⟨i, pi, hi⟩ := pack_one hE hb s es hns hs
    obtain ⟨j, pj, hj⟩ := pack_one hE hb t et hnt ht
    refine ⟨i + j, ?_, by omega⟩
    rw [← List.toFinset_eq_of_perm _ _ hp, List.toFinset_append]
    exact pi.join pj (List.disjoint_toFinset_iff_disjoint.mpr hdis)
termination_by l.length
decreasing_by all_goals assumption

private theorem join_words (L : List (List ℕ)) (hn : (L.flatMap cEdges).Nodup)
    (hp : ∀ l ∈ L, Packed (cEdges l).toFinset (cDesc l)) :
    Packed (L.flatMap cEdges).toFinset (L.map cDesc).sum := by
  induction L with
  | nil => simpa using Packed.empty
  | cons l L ih =>
    have h := List.nodup_append'.mp (show (cEdges l ++ L.flatMap cEdges).Nodup from hn)
    have p := ih h.2.1 fun w hw => hp w (List.mem_cons_of_mem l hw)
    simpa only [List.flatMap_cons, List.toFinset_append, List.map_cons, List.sum_cons] using
      (hp l List.mem_cons_self).join p (List.disjoint_toFinset_iff_disjoint.mpr h.2.2)

end WordSplit

/-- A list of nonempty bipartite cyclic words using each edge exactly once
packs the graph into at most its total number of two-step descents. -/
theorem word_pack {W A : Finset ℕ} {E : Edges} (hE : On W E) (hb : Crosses A E)
    (L : List (List ℕ)) (hn : (L.flatMap cEdges).Nodup) (hc : (L.flatMap cEdges).toFinset = E)
    (hl : ∀ l ∈ L, l ≠ []) : Packed E ((L.map cDesc).sum) := by
  rw [← hc]
  apply WordSplit.join_words L hn
  intro l hm
  have he : ∀ e ∈ cEdges l, e ∈ E := fun e h =>
    hc ▸ List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨l, hm, h⟩)
  obtain ⟨k, hp, hk⟩ := WordSplit.pack_one hE hb l he ((List.nodup_flatMap.mp hn).1 l hm) (hl l hm)
  exact hp.mono (by omega)

end EG
