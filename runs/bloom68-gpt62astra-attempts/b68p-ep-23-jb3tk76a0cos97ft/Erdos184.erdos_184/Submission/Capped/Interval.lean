import Submission.Layout

/-! Trim a simple path to its first and last eligible vertices. Outside the
retained interval only the two immediately adjacent edges can meet an
eligible vertex. In particular the singleton budget does not depend on the
number or density of eligible vertices along the path. -/

noncomputable section
open SimpleGraph ErdosGallaiPathPartition Finset
namespace EG.Capped
variable {V : Type*} {G : SimpleGraph V}

open Classical in
/-- Data to be closed by the router in the nondegenerate case. -/
structure Interval (p : PathPiece G) (A : Finset V) where
  body : PathPiece G
  subwalk : body.walk.IsSubwalk p.walk
  left_mem : body.src ∈ A
  right_mem : body.dst ∈ A
  distinct : body.src ≠ body.dst
  fringe : ES V
  fringe_sub : fringe ⊆ PathE p
  fringe_card : fringe.card ≤ 2
  sep : Disjoint fringe (PathE body)
  covers : ∀ e ∈ PathE p, Hits A e → e ∈ fringe ∪ PathE body

private def edgeAt {x y : V} (w : G.Walk x y) (k : ℕ) := s(w.getVert k, w.getVert (k+1))

private lemma edge_index {x y : V} (w : G.Walk x y) {e : Sym2 V} (he : e ∈ w.edges) :
    ∃ k < w.length, e = edgeAt w k := by
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp he
  exact ⟨k, by simpa using hk, he.symm.trans (Walk.getElem_edges hk)⟩

private lemma mem_slice {x y : V} (w : G.Walk x y) {i j k : ℕ}
    (hi : i ≤ k) (hk : k < j) (hj : j ≤ w.length) :
    edgeAt w k ∈ ((w.take j).drop i).edges := by
  rw [Walk.edges_drop, Walk.edges_take, List.mem_iff_getElem]
  refine ⟨k-i, by simp only [List.length_drop, List.length_take, Walk.length_edges, min_eq_left hj];
                  omega, ?_⟩
  rw [List.getElem_drop, List.getElem_take, Walk.getElem_edges]
  simp only [Nat.add_sub_of_le hi, edgeAt]

/-- With zero or one eligible vertex, singletons suffice. Otherwise return
one simple interval and an edge-disjoint fringe of at most two edges. -/
lemma trim (p : PathPiece G) (A : Finset V) :
    (∃ E ⊆ PathE p, E.card ≤ 2 ∧ ∀ e ∈ PathE p, Hits A e → e ∈ E) ∨
      Nonempty (Interval p A) := by
  classical
  let w := p.walk
  let I := (range (w.length + 1)).filter fun k => w.getVert k ∈ A
  have hI {k : ℕ} : k ∈ I ↔ k ≤ w.length ∧ w.getVert k ∈ A := by simp [I]
  by_cases hn : I.Nonempty
  case neg =>
    refine .inl ⟨∅, empty_subset _, by simp, ?_⟩
    intro e he ⟨v, hv, hve⟩
    have hs : v ∈ w.support := Walk.mem_support_of_mem_edges (List.mem_toFinset.mp he) hve
    obtain ⟨k, hk, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hs
    exact (hn ⟨k, hI.mpr ⟨hkl, hk ▸ hv⟩⟩).elim
  let i := I.min' hn
  let j := I.max' hn
  have hi : i ∈ I := I.min'_mem hn
  have hj : j ∈ I := I.max'_mem hn
  have hmin {t} (ht : t ∈ I) : i ≤ t := I.min'_le _ ht
  have hmax {t} (ht : t ∈ I) : t ≤ j := I.le_max' _ ht
  let r : PathPiece G := ⟨_, _, (w.take j).drop i, (p.isPath.take j).drop i⟩
  have hsub : r.walk.IsSubwalk w := ((w.take j).isSubwalk_drop i).trans (w.isSubwalk_take j)
  have hleft : r.src ∈ A := by
    change (w.take j).getVert i ∈ A
    simpa only [Walk.take_getVert, min_eq_right (hmin hj)] using (hI.mp hi).2
  have hright : r.dst ∈ A := (hI.mp hj).2
  let E := (PathE p \ PathE r).filter (Hits A)
  have hE : E ⊆ PathE p := (filter_subset ..).trans sdiff_subset
  have hsep : Disjoint E (PathE r) := sdiff_disjoint.mono_left (filter_subset ..)
  have hcover (e) (he : e ∈ PathE p) (hh : Hits A e) : e ∈ E ∪ PathE r := by
    by_cases hr : e ∈ PathE r
    · exact mem_union_right _ hr
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he, hr⟩, hh⟩)
  -- An edge in the fringe has index k with k or k+1 eligible, but not i ≤ k < j.
  have hbound : E ⊆ {edgeAt w (i-1), edgeAt w j} := by
    intro e he
    obtain ⟨hpr, v, hv, hve⟩ := mem_filter.mp he
    obtain ⟨hp, hr⟩ := mem_sdiff.mp hpr
    obtain ⟨k, hk, rfl⟩ := edge_index w (List.mem_toFinset.mp hp)
    have hout : ¬ (i ≤ k ∧ k < j) := fun h => hr (List.mem_toFinset.mpr
      (mem_slice w h.1 h.2 (hI.mp hj).1))
    have hends : k ∈ I ∨ k+1 ∈ I := by
      rcases Sym2.mem_iff.mp hve with h | h
      · exact .inl (hI.mpr ⟨hk.le, h ▸ hv⟩)
      · exact .inr (hI.mpr ⟨hk, h ▸ hv⟩)
    rcases hends with h | h
    · have := hmin h
      have := hmax h
      have heq : k = j := by omega
      simp [heq]
    · have := hmin h
      have := hmax h
      have heq : k = i-1 := by omega
      simp [heq]
  have hc : E.card ≤ 2 := (card_le_card hbound).trans card_le_two
  by_cases heq : r.src = r.dst
  · have hn := r.isPath.nil_iff_eq.mpr heq
    have hz : PathE r = ∅ := by simp [PathE, Walk.edges_eq_nil.mpr hn]
    exact .inl ⟨E, hE, hc, fun e he hit => by simpa [hz] using hcover e he hit⟩
  · exact .inr ⟨⟨r, hsub, hleft, hright, heq, E, hE, hc, hsep, hcover⟩⟩

end EG.Capped
