import Submission.E184.Cost
import Submission.GraphAux.BipartiteEG

/-! # Cost of decomposing a bipartite edge finset

Convert the graph decomposition to list cycles and single edges, then forget vertex
subtypes via embeddings. Only the support of the input edge finset needs to be finite.
-/

namespace Erdos184.EG

open SimpleGraph Function

namespace BipCost

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

private theorem pathEdges_map (f : V ↪ W) (l : List V) :
    pathEdges (l.map f) = (pathEdges l).map f.sym2Map := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => simpa using congrArg (insert s(f a, f b)) ih

private theorem cycleEdges_map (f : V ↪ W) (l : List V) :
    cycleEdges (l.map f) = (cycleEdges l).map f.sym2Map := by
  cases l with
  | nil => simp [cycleEdges]
  | cons x xs => simpa [cycleEdges] using pathEdges_map f (x :: xs ++ [x])

/-- Projecting a piece through an embedding preserves its shape. For a cycle this
maps the list of vertices itself, so neither distinctness nor length is lost. -/
theorem isPiece_map (f : V ↪ W) {S : ESet V} (h : IsPiece S) : IsPiece (S.map f.sym2Map) := by
  rcases h with ⟨a, b, hab, rfl⟩ | ⟨l, hl, hlen, rfl⟩
  · exact Or.inl ⟨f a, f b, f.injective.ne hab, by simp⟩
  · exact Or.inr ⟨l.map f, hl.map f.injective, by simpa using hlen, (cycleEdges_map f l).symm⟩

/-- Transfer an entire packing through an injective relabeling, at the same cost. -/
theorem cost_map (f : V ↪ W) {S : ESet V} {k : ℕ} (h : Cost S k) : Cost (S.map f.sym2Map) k := by
  obtain ⟨D, hp, hd, rfl, hn⟩ := h
  have hd' : (D : Set (ESet V)).PairwiseDisjoint (fun t ↦ t.map f.sym2Map) :=
    fun _ ha _ hb hne ↦ (Finset.disjoint_map _).mpr (hd ha hb hne)
  have h' := Cost.biUnion D (fun t ↦ t.map f.sym2Map) (fun _ ↦ 1) hd'
    (fun t ht ↦ Cost.piece (isPiece_map f (hp t ht)))
  simpa [Finset.map_eq_image, Finset.biUnion_image] using h'.mono (by simpa using hn : _ ≤ k)

private theorem pathEdges_support {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    pathEdges p.support = p.edges.toFinset := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hs : pathEdges (a :: q.support) = insert s(a,b) (pathEdges q.support) := by
      rw [← q.cons_tail_support, pathEdges_cons_cons]
    simpa [hs] using congrArg (insert s(a,b)) ih

private theorem cycleEdges_support {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    cycleEdges p.support = pathEdges (p.support ++ [a]) := by
  rw [← p.cons_tail_support]
  rfl

open scoped Classical in
/-- A connected 2-regular finite graph or a graph with exactly one edge gives a
list-based `IsPiece`. In the cycle case use the cycle on the connected component,
not just an arbitrary cycle contained in the graph. -/
theorem isPiece_edgeFinset [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] [Fintype G.edgeSet]
    (h : (G.Connected ∧ G.IsRegularOfDegree 2) ∨ G.edgeFinset.card = 1) : IsPiece G.edgeFinset := by
  rcases h with ⟨hc, hr⟩ | he
  · have hcard (x : V) : (G.neighborSet x).ncard = 2 := by
      rw [← Set.fintypeCard_eq_ncard, G.card_neighborSet_eq_degree, hr]
    have hcyc : G.IsCycles := fun {x} _ ↦ hcard x
    obtain ⟨v⟩ := hc.nonempty
    have hs (x : V) : x ∈ (G.connectedComponentMk v).supp :=
      ConnectedComponent.eq.mpr (hc.preconnected x v)
    obtain ⟨p, hp, hv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (hs v) (Set.nonempty_of_ncard_ne_zero (by rw [hcard]; decide))
    have hedge : G.edgeFinset = p.edges.toFinset := by
      ext e
      induction e using Sym2.ind with | h x y =>
      rw [mem_edgeFinset, mem_edgeSet, List.mem_toFinset, ← p.mem_edges_toSubgraph,
        Subgraph.mem_edgeSet]
      exact (hp.adj_toSubgraph_iff_of_isCycles hcyc (hv ▸ hs x) y).symm
    refine Or.inr ⟨p.dropLast.support, ?_, ?_, ?_⟩
    · rw [p.support_dropLast hp.not_nil]
      exact hp.nodup_dropLast_support
    · simpa [p.support_dropLast hp.not_nil] using hp.three_le_length
    · rw [cycleEdges_support, p.support_dropLast_concat hp.not_nil, pathEdges_support, hedge]
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp he
    induction e using Sym2.ind with | h x y =>
    have hx : s(x,y) ∈ G.edgeFinset := he ▸ Finset.mem_singleton_self _
    exact Or.inl ⟨x, y, (G.mem_edgeSet.mp (mem_edgeFinset.mp hx)).ne, he⟩

open scoped Classical in
/-- The subgraph-on-its-own-vertices convention in the graph decomposition is
compatible with the edge finset in the ambient vertex type. -/
theorem isPiece_subgraph [Fintype V] {G : SimpleGraph V} (H : G.Subgraph)
    (h : (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) :
    IsPiece H.edgeSet.toFinset := by
  let f : H.verts ↪ V := Embedding.subtype _
  have he : H.coe.edgeFinset.map f.sym2Map = H.edgeSet.toFinset := by
    apply Finset.coe_injective
    rw [Finset.coe_map, coe_edgeFinset, Set.coe_toFinset]
    exact H.image_coe_edgeSet_coe
  rw [← he]
  exact isPiece_map f (isPiece_edgeFinset _ h)

open scoped Classical in
/-- Turn any graph decomposition of the indicated shape into a `Cost` certificate. -/
theorem cost_of_decomposition [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {D : Finset G.Subgraph}
    (hD : ∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1)
    (hdec : IsDecomposition G D) : Cost G.edgeFinset D.card := by
  let part (H : G.Subgraph) := H.edgeSet.toFinset
  have hd : (D : Set _).PairwiseDisjoint part := by
    intro H hH K hK hne
    change Disjoint (part H) (part K)
    rw [← Finset.disjoint_coe]
    simpa only [part, Set.coe_toFinset] using hdec.1 hH hK hne
  have hc : D.biUnion part = G.edgeFinset := by
    apply Finset.coe_injective
    simpa only [Finset.coe_biUnion, Finset.mem_coe, part, Set.coe_toFinset, coe_edgeFinset] using hdec.2
  simpa [hc] using Cost.biUnion D part (fun _ ↦ 1) hd
    (fun H hH ↦ Cost.piece (isPiece_subgraph H (hD H hH)))

open scoped Classical in
/-- The finite bipartite graph theorem in edge-finset cost form. -/
theorem cost_edgeFinset [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsBipartite) :
    Cost G.edgeFinset (2 * Fintype.card V) := by
  obtain ⟨D, hD, hd, hn⟩ := Erdos184.exists_bipartite_decomposition G hG
  exact (cost_of_decomposition hD hd).mono hn

end BipCost

variable {V : Type*} [DecidableEq V]

/-- Bipartite edge-finset bound, charged only to the finite support `U`.
The ambient vertex type may be infinite and the coloring need not use both colors. -/
theorem Cost.of_bipartite {E : ESet V} {U : Finset V} (hOn : On E U)
    (b : V → Bool) (hb : ∀ a c, s(a,c) ∈ E → b a ≠ b c) : Cost E (2 * U.card) := by
  classical
  let f : U ↪ V := Embedding.subtype _
  let G : SimpleGraph U := fromEdgeSet (f.sym2Map ⁻¹' (E : Set (Sym2 V)))
  have adj (x y : U) : G.Adj x y ↔ s((x : V),(y : V)) ∈ E := by
    change (_ ∧ x ≠ y) ↔ _
    exact ⟨And.left, fun he ↦ ⟨he, fun hxy ↦ (hOn _ he).1
      (Sym2.mk_isDiag_iff.mpr (congrArg Subtype.val hxy))⟩⟩
  have hbip : G.IsBipartite := ⟨fun x ↦ finTwoEquiv.symm (b x.1), fun {x y} hxy ↦
    finTwoEquiv.symm.injective.ne (hb _ _ ((adj x y).mp hxy))⟩
  have hm (e : Sym2 U) : e ∈ G.edgeFinset ↔ f.sym2Map e ∈ E := by
    induction e using Sym2.ind with | h x y => exact mem_edgeFinset.trans (adj x y)
  have hmap : G.edgeFinset.map f.sym2Map = E := by
    ext e
    constructor
    · intro he
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp he
      exact (hm z).mp hz
    · induction e using Sym2.ind with | h x y =>
      intro he
      let x' : U := ⟨x, (hOn _ he).2 x (Sym2.mem_mk_left ..)⟩
      let y' : U := ⟨y, (hOn _ he).2 y (Sym2.mem_mk_right ..)⟩
      exact Finset.mem_map.mpr ⟨s(x',y'), (hm _).mpr he, rfl⟩
  simpa only [hmap, Fintype.card_coe] using BipCost.cost_map f (BipCost.cost_edgeFinset G hbip)

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Two finite sets of opposite-side vertices suffice; neither side type has to be finite. -/
theorem Cost.of_sum_finsets {E : ESet (α ⊕ β)} {A : Finset α} {B : Finset β}
    (h : ∀ e ∈ E, ∃ a ∈ A, ∃ b ∈ B, e = s(Sum.inl a, Sum.inr b)) :
    Cost E (2 * (A.card + B.card)) := by
  rw [← Finset.card_disjSum]
  refine Cost.of_bipartite (U := A.disjSum B) ?_ Sum.isLeft ?_
  · intro e he
    obtain ⟨a, ha, b, hb, rfl⟩ := h e he
    refine ⟨by simp, fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Finset.inl_mem_disjSum.mpr ha
    · exact Finset.inr_mem_disjSum.mpr hb
  · intro x y hxy
    obtain ⟨a, _, b, _, he⟩ := h _ hxy
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- A bipartite edge set directly on a sum of finite types: no support, coloring,
nonemptiness, or separate looplessness witness is required. -/
theorem Cost.of_sum [Fintype α] [Fintype β] {E : ESet (α ⊕ β)}
    (h : ∀ e ∈ E, ∃ a : α, ∃ b : β, e = s(Sum.inl a, Sum.inr b)) :
    Cost E (2 * (Fintype.card α + Fintype.card β)) := by
  simpa using Cost.of_sum_finsets (E := E) (A := Finset.univ) (B := Finset.univ) (by simpa using h)

end Erdos184.EG
