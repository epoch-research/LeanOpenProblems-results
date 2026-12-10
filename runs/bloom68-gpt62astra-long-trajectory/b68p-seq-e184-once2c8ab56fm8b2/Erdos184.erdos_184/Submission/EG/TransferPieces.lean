import Submission.EG.Basic

/-! # Realizing labeled edges and cyclic words in a simple graph

Label the vertices injectively by naturals and sort the two labels of each edge.
A packed piece made from these labels lifts to a subgraph whose edge set is
exactly the preimage of the piece under this encoding.
-/

open SimpleGraph

namespace EG.Transfer

variable {V : Type*} {G : SimpleGraph V}

/-- The sorted pair of vertex labels of an unordered pair. -/
def edgeLabel (i : V ↪ ℕ) (e : Sym2 V) : Edge :=
  (Sym2.sortEquiv (e.map i)).val

@[simp] theorem edgeLabel_mk (i : V ↪ ℕ) (x y : V) :
    edgeLabel i s(x, y) = edge (i x) (i y) := rfl

theorem edgeLabel_injective (i : V ↪ ℕ) : Function.Injective (edgeLabel i) :=
  Subtype.val_injective.comp (Sym2.sortEquiv.injective.comp (Sym2.map.injective i.injective))

open scoped Classical in
/-- A graph on a finite vertex type, as a finite set of canonical `EG.Edge`s. -/
noncomputable def labeledEdges [Fintype V] (i : V ↪ ℕ) (G : SimpleGraph V) : Edges :=
  G.edgeFinset.image (edgeLabel i)

/-- Sorting loses only the orientation: every encoded edge lifts in either
specified orientation, including the orientation used by a word. -/
private theorem lift_edge [Fintype V] {i : V ↪ ℕ} {a b : ℕ}
    (h : edge a b ∈ labeledEdges i G) :
    ∃ x y : V, i x = a ∧ i y = b ∧ G.Adj x y := by
  classical
  obtain ⟨e, he, hab⟩ := Finset.mem_image.mp h
  induction e using Sym2.ind with
  | h x y =>
    have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
    have heq : s(i x, i y) = s(a, b) := Sym2.sortEquiv.injective (Subtype.ext hab)
    rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨x, y, hx, hy, hxy⟩
    · exact ⟨y, x, hy, hx, hxy.symm⟩

/-- Lift a word with prescribed endpoints, following one edge at a time.
No inverse labeling or default vertex of `V` is required. -/
private theorem lift_walk [Fintype V] (i : V ↪ ℕ) (x z : V) (l : List ℕ)
    (h : edgesOf ((i x :: l) ++ [i z]) ⊆ labeledEdges i G) :
    ∃ p : G.Walk x z, p.support.map i = (i x :: l) ++ [i z] := by
  induction l generalizing x with
  | nil =>
    obtain ⟨v, w, hv, hw, hvw⟩ := lift_edge (a := i x) (b := i z) (h (Finset.mem_insert_self ..))
    obtain rfl := i.injective hv
    obtain rfl := i.injective hw
    exact ⟨hvw.toWalk, rfl⟩
  | cons a l ih =>
    obtain ⟨v, y, hv, hy, hvy⟩ := lift_edge (a := i x) (b := a) (h (Finset.mem_insert_self ..))
    obtain rfl := i.injective hv
    subst a
    obtain ⟨p, hp⟩ := ih y (fun _ he ↦ h (Finset.mem_insert_of_mem he))
    exact ⟨p.cons hvy, by simp [hp]⟩

/-- The edges of a lifted walk are precisely the consecutive pairs of its labels. -/
private theorem mem_walk_edges (i : V ↪ ℕ) {x z : V} (p : G.Walk x z) (e : Sym2 V) :
    e ∈ p.edges ↔ edgeLabel i e ∈ edgesOf (p.support.map i) := by
  induction p with
  | nil => simp [edgesOf]
  | @cons a b c hab p ih =>
    have hcons : edgesOf ((p.cons hab).support.map i) =
        insert (edgeLabel i s(a, b)) (edgesOf (p.support.map i)) := by
      simp only [Walk.support_cons, List.map_cons]
      rw [← p.cons_tail_support]
      rfl
    rw [hcons, Finset.mem_insert, (edgeLabel_injective i).eq_iff, Walk.edges_cons, List.mem_cons, ih]

private theorem cycle_of_support (i : V ↪ ℕ) {x : V} {p : G.Walk x x} {a : ℕ} {l : List ℕ}
    (hp : p.support.map i = (a :: l) ++ [a]) (hn : (a :: l).Nodup) (hl : 2 ≤ l.length) :
    p.IsCycle := by
  have hlen : 3 ≤ p.length := by
    have h := congrArg List.length hp
    simp only [List.length_map, Walk.length_support, List.length_append, List.length_cons,
      List.length_nil] at h
    omega
  refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨p.tail.isPath_def.mpr ?_, hlen⟩
  rw [p.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega))]
  apply List.Nodup.of_map i
  rw [List.map_tail, hp]
  exact List.nodup_append_comm.mpr (show ([a] ++ l).Nodup from hn)

open scoped Classical in
/-- A predicate on the component graph itself, so the classical finite
instances are chosen on its own vertex type. -/
abbrev CycleOrEdge {U : Type*} [Fintype U] (K : SimpleGraph U) : Prop :=
  (K.Connected ∧ K.IsRegularOfDegree 2) ∨ K.edgeFinset.card = 1

open scoped Classical in
private theorem cycle_shape [Fintype V] {x : V} {p : G.Walk x x} (hp : p.IsCycle) :
    CycleOrEdge p.toSubgraph.coe := by
  left
  refine ⟨p.toSubgraph_connected.coe, ?_⟩
  intro y
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp y.property)

private theorem card_coe_edges (H : G.Subgraph) [T : Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  calc H.coe.edgeFinset.card = H.coe.edgeSet.ncard := (@Set.ncard_eq_toFinset_card' _ _ T).symm
       _ = (Sym2.map (↑) '' H.coe.edgeSet : Set (Sym2 V)).ncard :=
         (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
       _ = H.edgeSet.ncard := by rw [H.image_coe_edgeSet_coe]

open scoped Classical in
/-- A singleton or cyclic word in the labeled edges of `G` is represented by
an actual cycle-or-edge subgraph of `G`, with no extra edges. -/
theorem piece_subgraph [Fintype V] (i : V ↪ ℕ) {E : Edges}
    (hs : E ⊆ labeledEdges i G) (hp : IsPiece E) :
    ∃ H : G.Subgraph, CycleOrEdge H.coe ∧ H.edgeSet = edgeLabel i ⁻¹' (E : Set Edge) := by
  rcases hp with ⟨a, b, hab, rfl⟩ | ⟨a, l, hn, hl, rfl⟩
  · have he : edge a b = (a, b) := by simp [edge, hab.le]
    obtain ⟨x, y, hx, hy, hxy⟩ := lift_edge (a := a) (b := b) (hs (by rw [he]; simp))
    refine ⟨G.subgraphOfAdj hxy, Or.inr ?_, ?_⟩
    · rw [card_coe_edges, SimpleGraph.edgeSet_subgraphOfAdj, Set.ncard_singleton]
    · have hcode : edgeLabel i s(x, y) = (a, b) := by rw [edgeLabel_mk, hx, hy, he]
      rw [SimpleGraph.edgeSet_subgraphOfAdj, ← hcode]
      ext e
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Finset.mem_coe, Finset.mem_singleton,
        (edgeLabel_injective i).eq_iff]
  · have hx : ∃ x : V, i x = a := by
      cases l with
      | nil => simp at hl
      | cons b l =>
        obtain ⟨x, _, hx, _⟩ := lift_edge (a := a) (b := b) (hs (Finset.mem_insert_self ..))
        exact ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨p, hword⟩ := lift_walk i x x l hs
    refine ⟨p.toSubgraph, cycle_shape (cycle_of_support i hword hn hl), ?_⟩
    ext e
    rw [Walk.mem_edges_toSubgraph, Set.mem_preimage, Finset.mem_coe, ← hword]
    exact mem_walk_edges i p e

end EG.Transfer
