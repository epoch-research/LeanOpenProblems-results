import Submission.Radius

/-!
# Shortest-path spanning trees

A finite connected graph has a spanning tree preserving distances from a fixed
root. Choose one edge toward the root at each non-root vertex. Induction on
distance proves connectivity, and the edge count certifies that this is a tree.
-/

namespace Erdos74Radius

open Finset SimpleGraph

/-- Every non-root vertex has a neighbor one step nearer the root. -/
lemma exists_distance_parent {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (r v : V) (hv : v ≠ r) :
    ∃ w, G.Adj w v ∧ G.dist r w + 1 = G.dist r v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v r
  cases p with
  | nil => exact (hv rfl).elim
  | @cons v w r h p =>
      refine ⟨w, h.symm, ?_⟩
      have h₁ : G.dist r w ≤ p.length := by
        rw [SimpleGraph.dist_comm]
        exact SimpleGraph.dist_le p
      have h₂ : G.dist r v ≤ G.dist r w + 1 := by
        have := hG.dist_triangle (u := r) (v := w) (w := v)
        simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr h.symm] using this
      have hlen : p.length + 1 = G.dist r v := by
        simpa only [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm (u := v) (v := r)]
          using hp
      omega

/-- A BFS spanning tree preserves all distances from its root. -/
theorem exists_spanningTree_dist_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (r : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, T.dist r v = G.dist r v := by
  classical
  let parent (v : V) : V :=
    if hv : v = r then r else (exists_distance_parent hG r v hv).choose
  have hparent (v : V) (hv : v ≠ r) :
      G.Adj (parent v) v ∧ G.dist r (parent v) + 1 = G.dist r v := by
    dsimp only [parent]
    rw [dif_neg hv]
    exact (exists_distance_parent hG r v hv).choose_spec
  let E : Finset (Sym2 V) := (Finset.univ.erase r).image (fun v => s(parent v, v))
  let T : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hTG : T ≤ G := by
    rw [SimpleGraph.fromEdgeSet_le]
    rintro e ⟨he, _⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    exact (hparent v (Finset.mem_erase.mp hv).1).1
  have hstep (v : V) (hv : v ≠ r) : T.Adj (parent v) v := by
    change s(parent v, v) ∈ (E : Set (Sym2 V)) ∧ parent v ≠ v
    refine ⟨?_, (hparent v hv).1.ne⟩
    exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩, rfl⟩
  have hwalk : ∀ n : ℕ, ∀ v : V, G.dist r v = n →
      ∃ p : T.Walk r v, p.length = G.dist r v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro v hvn
        by_cases hv : v = r
        · subst v
          exact ⟨SimpleGraph.Walk.nil, by simp⟩
        · have hdist := (hparent v hv).2
          obtain ⟨p, hp⟩ := ih (G.dist r (parent v)) (by omega) (parent v) rfl
          exact ⟨p.concat (hstep v hv), by simpa [hp] using hdist⟩
  have hTc : T.Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable T).mpr
    refine ⟨r, fun v => ?_⟩
    obtain ⟨p, _⟩ := hwalk (G.dist r v) v rfl
    exact p.reachable
  have hcard : T.edgeFinset.card + 1 ≤ Fintype.card V := by
    have hsub : T.edgeFinset ⊆ E := by
      intro e he
      have he' : e ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      rw [SimpleGraph.edgeSet_fromEdgeSet] at he'
      exact he'.1
    have h₁ := Finset.card_le_card hsub
    have h₂ : E.card ≤ (Finset.univ.erase r).card := Finset.card_image_le
    have h₃ := Finset.card_erase_add_one (Finset.mem_univ r)
    simp only [Finset.card_univ] at h₃
    omega
  have hT : T.IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hTc, le_antisymm ?_ hTc.card_vert_le_card_edgeSet_add_one⟩
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card] using hcard
  refine ⟨T, hTG, hT, fun v => ?_⟩
  obtain ⟨p, hp⟩ := hwalk (G.dist r v) v rfl
  apply le_antisymm
  · exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨q, hq⟩ := hTc.exists_walk_length_eq_dist r v
    have := SimpleGraph.dist_le (q.mapLe hTG)
    simpa only [SimpleGraph.Walk.length_mapLe, hq] using this

/-- The shortest-path spanning tree has no greater root height than the graph. -/
theorem exists_spanningTree_height_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (r : V) (R : ℕ)
    (hR : ∀ v, G.dist r v ≤ R) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, T.dist r v ≤ R := by
  obtain ⟨T, hTG, hT, hd⟩ := exists_spanningTree_dist_eq hG r
  exact ⟨T, hTG, hT, fun v => (hd v).trans_le (hR v)⟩

end Erdos74Radius
