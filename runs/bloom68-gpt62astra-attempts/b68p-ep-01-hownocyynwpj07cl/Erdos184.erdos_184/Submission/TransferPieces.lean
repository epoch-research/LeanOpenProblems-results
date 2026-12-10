import Submission.Base

/-! # Realizing labelled pieces in a finite simple graph

An injective labelling of the vertices also labels the unordered edges injectively.
We lift a cycle word one edge at a time, without needing a vertex for labels outside
the image (or a default vertex when the graph is empty).
-/

namespace EG184.TransferProof
open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
noncomputable def encoded (G : SimpleGraph V) (f : V ↪ ℕ) : Edges :=
  G.edgeFinset.map f.sym2Map

lemma mem_encoded (f : V ↪ ℕ) (e : Sym2 V) :
    f.sym2Map e ∈ encoded G f ↔ e ∈ G.edgeSet := by
  classical
  exact (Finset.mem_map' f.sym2Map).trans mem_edgeFinset

private lemma endpoints (f : V ↪ ℕ) {x y : ℕ} (he : s(x,y) ∈ encoded G f) :
    ∃ u v : V, f u = x ∧ f v = y ∧ G.Adj u v := by
  classical
  obtain ⟨e, hem, heq⟩ := Finset.mem_map.mp he
  obtain ⟨u,v⟩ := e
  have huv : G.Adj u v := mem_edgeFinset.mp hem
  change s(f u, f v) = s(x,y) at heq
  rcases Sym2.eq_iff.mp heq with h | h
  · exact ⟨u,v,h.1,h.2,huv⟩
  · exact ⟨v,u,h.2,h.1,huv.symm⟩

lemma encoded_on (G : SimpleGraph V) (f : V ↪ ℕ) :
    On (encoded G f) (Finset.univ.map f) := by
  intro x y he
  obtain ⟨u,v,rfl,rfl,huv⟩ := endpoints f he
  exact ⟨Finset.mem_map_of_mem f (Finset.mem_univ _),
    Finset.mem_map_of_mem f (Finset.mem_univ _), fun h => huv.ne (f.injective h)⟩

open scoped Classical in
def Good (H : G.Subgraph) : Prop :=
  (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1

open scoped Classical in
private lemma card_edges (H : G.Subgraph) : H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [edgeFinset, ← Set.ncard_eq_toFinset_card', ← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

lemma edge_piece (f : V ↪ ℕ) {x y : ℕ} (he : s(x,y) ∈ encoded G f) :
    ∃ H : G.Subgraph, Good H ∧
      ∀ e : Sym2 V, e ∈ H.edgeSet ↔ f.sym2Map e ∈ ({s(x,y)} : Edges) := by
  classical
  obtain ⟨u,v,rfl,rfl,h⟩ := endpoints f he
  refine ⟨G.subgraphOfAdj h, Or.inr ?_, ?_⟩
  · rw [card_edges, G.edgeSet_subgraphOfAdj h, Set.ncard_singleton]
  · intro e
    rw [G.edgeSet_subgraphOfAdj h, Set.mem_singleton_iff, Finset.mem_singleton]
    change e = s(u,v) ↔ f.sym2Map e = f.sym2Map s(u,v)
    exact f.sym2Map.injective.eq_iff.symm

/-- Lift a word with prescribed endpoint labels to a walk with exactly that support word. -/
private lemma lift_word (f : V ↪ ℕ) (v z : V) (t : List ℕ)
    (h : pathEdges (f v :: (t ++ [f z])) ⊆ encoded G f) :
    ∃ p : G.Walk v z, p.support.map f = f v :: (t ++ [f z]) := by
  induction t generalizing v with
  | nil =>
    have he : f.sym2Map s(v,z) ∈ encoded G f := h (Finset.mem_insert_self ..)
    have hvz : G.Adj v z := (mem_encoded f _).mp he
    exact ⟨.cons hvz .nil, rfl⟩
  | cons y t ih =>
    have he : s(f v, y) ∈ encoded G f := h (Finset.mem_insert_self ..)
    obtain ⟨u,w,hu,rfl,huw⟩ := endpoints f he
    obtain rfl := f.injective hu
    obtain ⟨p,hp⟩ := ih w ((Finset.subset_insert ..).trans h)
    exact ⟨.cons huw p, by rw [Walk.support_cons, List.map_cons, hp]; rfl⟩

omit [Fintype V] in
/-- Testing membership of an ambient edge in a walk subgraph agrees with testing
its label against `pathEdges` of the labelled support. -/
private lemma walk_tracks (f : V ↪ ℕ) {v w : V} (p : G.Walk v w) (e : Sym2 V) :
    e ∈ p.toSubgraph.edgeSet ↔ f.sym2Map e ∈ pathEdges (p.support.map f) := by
  rw [p.mem_edges_toSubgraph]
  induction p with
  | nil => simp [pathEdges]
  | @cons u v w h p ih =>
    have step : pathEdges (f u :: p.support.map f) =
        insert s(f u, f v) (pathEdges (p.support.map f)) := by
      rw [← p.cons_tail_support, List.map_cons, pathEdges]
    rw [Walk.edges_cons, List.mem_cons, Walk.support_cons, List.map_cons, step, Finset.mem_insert, ih]
    have hinj : (f.sym2Map e = s(f u, f v)) ↔ e = s(u,v) :=
      f.sym2Map.injective.eq_iff (a := e) (b := s(u,v))
    rw [hinj]

lemma cycle_piece (f : V ↪ ℕ) (l : List ℕ) (hd : l.Nodup) (hl : 3 ≤ l.length)
    (h : cycleEdges l ⊆ encoded G f) :
    ∃ H : G.Subgraph, Good H ∧
      ∀ e : Sym2 V, e ∈ H.edgeSet ↔ f.sym2Map e ∈ cycleEdges l := by
  classical
  cases l with
  | nil => simp at hl
  | cons x t =>
    have hx : ∃ v : V, f v = x := by
      cases t with
      | nil => simp at hl
      | cons y t =>
        have he : s(x,y) ∈ encoded G f := h (Finset.mem_insert_self ..)
        obtain ⟨v, _, hv, _, _⟩ := endpoints f he
        exact ⟨v,hv⟩
    obtain ⟨v,rfl⟩ := hx
    obtain ⟨p,hp⟩ := lift_word f v v t h
    have hlen : 3 ≤ p.length := by
      have he := congrArg List.length hp
      simp only [List.length_map, Walk.length_support, List.length_cons, List.length_append] at he hl
      omega
    have hc : p.IsCycle := by
      refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, hlen⟩
      rw [p.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega))]
      apply List.Nodup.of_map f
      rw [List.map_tail, hp, List.tail_cons]
      exact List.nodup_append_comm.mpr hd
    refine ⟨p.toSubgraph, Or.inl ⟨p.toSubgraph_connected.coe, ?_⟩, ?_⟩
    · intro w
      rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
      exact hc.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.property)
    · intro e
      change e ∈ p.toSubgraph.edgeSet ↔ f.sym2Map e ∈ pathEdges (f v :: (t ++ [f v]))
      rw [← hp]
      exact walk_tracks f p e

end EG184.TransferProof
