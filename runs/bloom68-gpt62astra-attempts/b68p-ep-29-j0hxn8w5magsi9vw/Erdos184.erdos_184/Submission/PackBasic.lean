import Submission.Pack
import Submission.Separation

/-!
# Edge packing operations

`GoodPiece` and `Packs` count actual unordered edges with multiplicity. This
file assembles packings, changes vertex types along embeddings, and relates
these certificates to mathlib cycles and finite subgraph decompositions.
`exists_strip_long_cycles` gives a short-cycle residual and a packing of
exactly the edges removed.
-/

namespace EG184

open SimpleGraph

universe u v
variable {V : Type u} {W : Type v}

namespace Strand

/-- Relabel the vertices, preserving the order of traversal. -/
def map (f : V → W) : Strand V → Strand W
  | point x => point (f x)
  | cons x p => cons (f x) (map f p)

@[simp] theorem vertices_map (f : V → W) (p : Strand V) :
    (p.map f).vertices = p.vertices.map f := by induction p <;> simp [map, *]

@[simp] theorem tip_map (f : V → W) (p : Strand V) : (p.map f).tip = f p.tip := by
  cases p <;> rfl

@[simp] theorem base_map (f : V → W) (p : Strand V) : (p.map f).base = f p.base := by
  induction p <;> simp [map, *]

@[simp] theorem edges_map (f : V → W) (p : Strand V) :
    (p.map f).edges = p.edges.map (Sym2.map f) := by induction p <;> simp [map, *]

@[simp] theorem circuit_map (f : V → W) (p : Strand V) :
    (p.map f).circuit = p.circuit.map (Sym2.map f) := by simp [circuit]

@[simp] theorem circuit_rev (p : Strand V) : p.rev.circuit = p.circuit := by
  simp [circuit, Sym2.eq_swap]

@[simp] theorem base_mem_vertices (p : Strand V) : p.base ∈ p.vertices := by
  induction p <;> simp [*]

theorem length_vertices (p : Strand V) : p.vertices.length = p.edges.card + 1 := by
  induction p <;> simp [*]

@[simp] theorem card_circuit (p : Strand V) : p.circuit.card = p.vertices.length := by
  simp [circuit, length_vertices]

theorem base_ne_tip (p : Strand V) (hs : p.vertices.Nodup) (hl : 2 ≤ p.vertices.length) :
    p.base ≠ p.tip := by
  cases p with
  | point => simp at hl
  | cons x p =>
    change p.base ≠ x
    rintro rfl
    exact (List.nodup_cons.mp hs).1 p.base_mem_vertices

end Strand

variable {M : Multiset (Sym2 V)} {E F : Finset (Sym2 V)} {k l : ℕ}

/-- The unordered edge between two distinct vertices is a good piece. -/
theorem GoodPiece.edge {x y : V} (h : x ≠ y) : GoodPiece {s(x,y)} :=
  Or.inl ⟨x, y, h, rfl⟩

theorem GoodPiece.singleton {e : Sym2 V} (h : ¬e.IsDiag) : GoodPiece {e} := by
  induction e using Sym2.inductionOn with | _ x y => exact GoodPiece.edge h

theorem GoodPiece.of_circuit {p : Strand V} (hs : p.vertices.Nodup)
    (hl : 3 ≤ p.vertices.length) : GoodPiece p.circuit := Or.inr ⟨p, hs, hl, rfl⟩

theorem GoodPiece.ne_zero (h : GoodPiece M) : M ≠ 0 := by
  obtain ⟨x,y,_,rfl⟩ | ⟨p,_,_,rfl⟩ := h <;> simp [Strand.circuit]

theorem GoodPiece.not_isDiag (h : GoodPiece M) {e : Sym2 V} (he : e ∈ M) : ¬e.IsDiag := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro hxy
    obtain rfl : x = y := hxy
    obtain ⟨a,b,hab,rfl⟩ | ⟨p,hs,hl,rfl⟩ := h
    · have eq := Multiset.mem_singleton.mp he
      simpa [← eq] using (show ¬s(a,b).IsDiag from hab)
    · rcases Multiset.mem_cons.mp he with eq | he
      · have hn := p.base_ne_tip hs (by omega)
        simpa [← eq] using (show ¬s(p.base,p.tip).IsDiag from hn)
      · exact p.diag_not_mem_edges hs x he

/-- Relabel a good piece injectively (non-injective relabeling need not work). -/
theorem GoodPiece.map (h : GoodPiece M) (f : V ↪ W) : GoodPiece (M.map (Sym2.map f)) := by
  obtain ⟨x,y,hxy,rfl⟩ | ⟨p,hs,hl,rfl⟩ := h
  · simpa using GoodPiece.edge (f.injective.ne hxy)
  · rw [← Strand.circuit_map]
    exact GoodPiece.of_circuit (by simpa using hs.map f.injective) (by simpa using hl)

/-- Increase the budget without changing the certificate. -/
theorem Packs.mono (h : Packs E k) (hkl : k ≤ l) : Packs E l := by
  obtain ⟨Q, hQ, he, hn⟩ := h
  exact ⟨Q, hQ, he, hn.trans hkl⟩

@[simp] theorem Packs.empty (k : ℕ) : Packs (∅ : Finset (Sym2 V)) k :=
  ⟨[], by simp, rfl, Nat.zero_le _⟩

/-- One piece consumes one unit. -/
theorem GoodPiece.packs_val (h : GoodPiece E.val) : Packs E 1 :=
  ⟨[E.val], by simpa using h, by simp, le_rfl⟩

theorem Packs.singleton {e : Sym2 V} (h : ¬e.IsDiag) : Packs {e} 1 :=
  GoodPiece.packs_val (GoodPiece.singleton h)

/-- Concatenate the two lists. Disjointness makes multiset addition exactly
finset union; no deduction in the budget is made for a shared vertex. -/
theorem Packs.disjUnion (hE : Packs E k) (hF : Packs F l) (hd : Disjoint E F) :
    Packs (E.disjUnion F hd) (k + l) := by
  obtain ⟨Q, hQ, heQ, hlenQ⟩ := hE
  obtain ⟨R, hR, heR, hlenR⟩ := hF
  refine ⟨Q ++ R, ?_, ?_, ?_⟩
  · exact fun M hM => (List.mem_append.mp hM).elim (hQ M) (hR M)
  · change (Q ++ R).sum = E.val + F.val
    rw [List.sum_append, heQ, heR]
  · simpa using Nat.add_le_add hlenQ hlenR

theorem Packs.union [DecidableEq V] (hE : Packs E k) (hF : Packs F l) (hd : Disjoint E F) :
    Packs (E ∪ F) (k + l) := by simpa [Finset.disjUnion_eq_union] using hE.disjUnion hF hd

/-- Put a packed difference back together with its packed subfamily. -/
theorem Packs.sdiff_union [DecidableEq V] (hd : Packs (E \ F) k) (hF : Packs F l)
    (hFE : F ⊆ E) : Packs E (k + l) := by
  simpa only [Finset.sdiff_union_of_subset hFE] using hd.union hF disjoint_sdiff_self_left

/-- Telescope successive packed differences in a chain of edge finsets. -/
theorem Packs.sdiff_trans [DecidableEq V] {D : Finset (Sym2 V)}
    (hEF : Packs (E \ F) k) (hFD : Packs (F \ D) l) (hFE : F ⊆ E) (hDF : D ⊆ F) :
    Packs (E \ D) (k + l) := by
  have hd : Disjoint (E \ F) (F \ D) := disjoint_sdiff_self_left.mono_right Finset.sdiff_subset
  simpa only [Finset.sdiff_union_sdiff_cancel hFE hDF] using hEF.union hFD hd

/-- Pay for every non-diagonal edge separately, regardless of its endpoints. -/
theorem Packs.singletons (E : Finset (Sym2 V)) (hn : ∀ e ∈ E, ¬e.IsDiag) : Packs E E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => exact Packs.empty _
  | insert e E he ih =>
    have hp := Packs.singleton (hn e (Finset.mem_insert_self ..))
    have hq := ih (fun x hx => hn x (Finset.mem_insert_of_mem hx))
    simpa [he, Nat.add_comm] using hp.union hq (Finset.disjoint_singleton_left.mpr he)

theorem Packs.of_subset_edgeSet (G : SimpleGraph V) (h : (E : Set (Sym2 V)) ⊆ G.edgeSet) :
    Packs E E.card := Packs.singletons E fun _ he => G.not_isDiag_of_mem_edgeSet (h he)

open scoped Classical in
theorem Packs.edgeFinset [Fintype V] (G : SimpleGraph V) : Packs G.edgeFinset G.edgeFinset.card :=
  Packs.singletons _ fun _ => G.not_isDiag_of_mem_edgeFinset

/-- Finite assembly with a separate budget for each index. Only disjointness
on the indexing finset is needed. -/
theorem Packs.biUnion {ι : Type*} [DecidableEq V] (s : Finset ι) {A : ι → Finset (Sym2 V)}
    {b : ι → ℕ} (hp : ∀ i ∈ s, Packs (A i) (b i)) (hd : (s : Set ι).PairwiseDisjoint A) :
    Packs (s.biUnion A) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hm : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have hq := ih (fun j hj => hp j (hm j hj)) (hd.subset (fun _ hj => hm _ hj))
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    apply (hp i (Finset.mem_insert_self ..)).union hq
    exact (Finset.disjoint_biUnion_right ..).mpr fun j hj =>
      hd (Finset.mem_insert_self ..) (hm j hj) (fun hij => hi (hij ▸ hj))

open scoped Classical in
theorem Packs.biUnion_univ {ι : Type*} [Fintype ι] {A : ι → Finset (Sym2 V)} {b : ι → ℕ}
    (hp : ∀ i, Packs (A i) (b i)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    Packs (Finset.univ.biUnion A) (∑ i, b i) :=
  Packs.biUnion _ (fun i _ => hp i) (fun _ _ _ _ hij => hd hij)

private theorem sum_map_multiset {α β : Type*} (f : α → β) (Q : List (Multiset α)) :
    (Q.map (Multiset.map f)).sum = Q.sum.map f := by induction Q <;> simp [*]

/-- Transport an entire packing along an embedding of vertex types. -/
theorem Packs.map (h : Packs E k) (f : V ↪ W) : Packs (E.map f.sym2Map) k := by
  obtain ⟨Q, hQ, he, hn⟩ := h
  refine ⟨Q.map (Multiset.map (Sym2.map f)), ?_, ?_, by simpa using hn⟩
  · intro M hM
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hM
    exact (hQ _ hN).map f
  · rw [sum_map_multiset, he]; rfl

/-- Image version for a packing on the actual vertices of a bag. -/
theorem Packs.map_subtype [DecidableEq V] {P : Finset V} {A : Finset (Sym2 P)}
    (h : Packs A k) : Packs (A.image (Sym2.map (Subtype.val : P → V))) k := by
  let f : P ↪ V := Function.Embedding.subtype (· ∈ P)
  change Packs (A.image f.sym2Map) k
  rw [← Finset.map_eq_image]
  exact h.map f

/-- The bag on vertex type `P`, with just the assigned edges `E`, not all
ambient induced edges. Defined even if the ambient vertex type is infinite. -/
def pieceGraph (P : Finset V) (E : Finset (Sym2 V)) : SimpleGraph P :=
  (fromEdgeSet (E : Set (Sym2 V))).induce (P : Set V)

open scoped Classical in
@[simp] theorem mem_pieceGraph_edgeFinset {P : Finset V} {e : Sym2 P} :
    e ∈ (pieceGraph P E).edgeFinset ↔
      e.map (Subtype.val : P → V) ∈ E ∧ ¬(e.map Subtype.val).IsDiag := by
  induction e using Sym2.inductionOn with | _ x y => exact mem_edgeFinset.trans Iff.rfl

open scoped Classical in
/-- Extending the assigned bag graph back to ambient edges recovers exactly
`E`. Loop-freeness and support on `P` are the only hypotheses. -/
theorem map_pieceGraph_edgeFinset {P : Finset V} (hs : E ⊆ P.sym2) (hn : ∀ e ∈ E, ¬e.IsDiag) :
    (pieceGraph P E).edgeFinset.map (Function.Embedding.subtype (· ∈ P)).sym2Map = E := by
  ext e
  constructor
  · intro he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp he
    exact (mem_pieceGraph_edgeFinset.mp hz).1
  · intro he
    let z : Sym2 P := e.attachWith (Finset.mem_sym2_iff.mp (hs he))
    have hz : z.map Subtype.val = e := Sym2.attachWith_map_subtypeVal _
    refine Finset.mem_map.mpr ⟨z, mem_pieceGraph_edgeFinset.mpr ?_, hz⟩
    rw [hz]; exact ⟨he, hn e he⟩

open scoped Classical in
theorem Packs.of_pieceGraph {P : Finset V} (h : Packs (pieceGraph P E).edgeFinset k)
    (hs : E ⊆ P.sym2) (hn : ∀ e ∈ E, ¬e.IsDiag) : Packs E k := by
  rw [← map_pieceGraph_edgeFinset hs hn]
  exact h.map (Function.Embedding.subtype (· ∈ P))

open scoped Classical in
/-- Reassemble the packings found by recursion on the bag vertex types of a
sparse piece split. Budgets add, including when there are empty bags. -/
theorem IsPieceSplit.packs {G : SimpleGraph V} {S : Finset V} {n : ℕ} {P : Fin n → Finset V}
    {A : Fin n → Finset (Sym2 V)} (h : IsPieceSplit G S P A) {b : Fin n → ℕ}
    (hp : ∀ i, Packs (pieceGraph (P i) (A i)).edgeFinset (b i)) :
    Packs (edgesWithin G S) (∑ i, b i) := by
  rw [← h.edgeUnion]
  apply Packs.biUnion_univ (hd := h.disjointEdges)
  intro i
  apply (hp i).of_pieceGraph (h.supported i)
  intro e he
  have hm : e ∈ edgesWithin G S := h.edgeUnion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩
  exact G.not_isDiag_of_mem_edgeSet (Finset.mem_filter.mp hm).2

/- ## Circuits and closed mathlib walks -/

namespace Strand

/-- Store the whole support of a mathlib walk as a nonempty strand. -/
def ofWalk {G : SimpleGraph V} {x y : V} : G.Walk x y → Strand V
  | .nil => .point x
  | .cons _ q => .cons x (ofWalk q)

@[simp] theorem vertices_ofWalk {G : SimpleGraph V} {x y : V} (q : G.Walk x y) :
    (ofWalk q).vertices = q.support := by induction q <;> simp [ofWalk, *]

@[simp] theorem tip_ofWalk {G : SimpleGraph V} {x y : V} (q : G.Walk x y) :
    (ofWalk q).tip = x := by cases q <;> rfl

@[simp] theorem base_ofWalk {G : SimpleGraph V} {x y : V} (q : G.Walk x y) :
    (ofWalk q).base = y := by induction q <;> simp [ofWalk, *]

@[simp] theorem edges_ofWalk {G : SimpleGraph V} {x y : V} (q : G.Walk x y) :
    (ofWalk q).edges = (q.edges : Multiset (Sym2 V)) := by induction q <;> simp [ofWalk, *]

/-- Start at the base, cross the closing edge, and walk back down the strand. -/
def closedWalk (G : SimpleGraph V) (p : Strand V) (h : ∀ e ∈ p.circuit, e ∈ G.edgeSet) :
    G.Walk p.base p.base :=
  Walk.cons (G.mem_edgeSet.mp (h _ (Multiset.mem_cons_self ..)))
    (p.toWalk G (fun e he => h e (Multiset.mem_cons_of_mem he)))

@[simp] theorem edges_closedWalk (G : SimpleGraph V) (p : Strand V) (h) :
    (↑(p.closedWalk G h).edges : Multiset (Sym2 V)) = p.circuit := by
  change s(p.base,p.tip) ::ₘ (↑(p.toWalk G _).edges : Multiset _) = s(p.base,p.tip) ::ₘ p.edges
  rw [edges_toWalk]

@[simp] theorem length_closedWalk (G : SimpleGraph V) (p : Strand V) (h) :
    (p.closedWalk G h).length = p.vertices.length := by
  simpa only [Multiset.coe_card, Walk.length_edges, card_circuit] using
    congrArg Multiset.card (p.edges_closedWalk G h)

theorem isCycle_closedWalk {G : SimpleGraph V} (p : Strand V) (h : ∀ e ∈ p.circuit, e ∈ G.edgeSet)
    (hs : p.vertices.Nodup) (hl : 3 ≤ p.vertices.length) : (p.closedWalk G h).IsCycle := by
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  exact ⟨by simp [closedWalk, Walk.isPath_def, hs], by simpa using hl⟩

end Strand

/-- Forget the first (closing) edge of a cycle. Its remaining support is
vertex-simple; closing the resulting strand restores the *edge multiset*. -/
theorem goodPiece_of_isCycle {G : SimpleGraph V} {x : V} {c : G.Walk x x} (hc : c.IsCycle) :
    GoodPiece (c.edges : Multiset (Sym2 V)) := by
  cases c with
  | nil => exact (hc.not_nil Walk.nil_nil).elim
  | cons h q =>
    have hq := ((Walk.cons_isCycle_iff q h).mp hc).1.support_nodup
    have hl : 3 ≤ q.support.length := by simpa [Walk.length_support] using hc.three_le_length
    simpa [Strand.circuit] using
      GoodPiece.of_circuit (p := Strand.ofWalk q) (by simpa using hq) (by simpa using hl)

/-- Close a payload path by an internally disjoint return path, accounting for
both edge lists. The length condition excludes doubling a single edge. -/
theorem GoodPiece.of_paths {G : SimpleGraph V} {x y : V} {p : G.Walk x y} {q : G.Walk y x}
    (hp : p.IsPath) (hq : q.IsPath) (hd : p.support.tail.Disjoint q.support.tail)
    (hl : 1 < p.length ∨ 1 < q.length) :
    GoodPiece ((p.edges : Multiset (Sym2 V)) + (q.edges : Multiset (Sym2 V))) := by
  simpa only [Walk.edges_append, Multiset.coe_add] using
    goodPiece_of_isCycle (hp.isCycle_append hq hd hl)

/-- In a specified host, a good piece is exactly one of its singleton edges
or the edge multiset of one of its simple cycles. -/
theorem goodPiece_iff_edge_or_cycle {G : SimpleGraph V} (hg : ∀ e ∈ M, e ∈ G.edgeSet) :
    GoodPiece M ↔ (∃ x y, G.Adj x y ∧ M = {s(x,y)}) ∨
      ∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ M = (c.edges : Multiset (Sym2 V)) := by
  constructor
  · rintro (⟨x,y,_,rfl⟩ | ⟨p,hs,hl,rfl⟩)
    · exact Or.inl ⟨x,y,G.mem_edgeSet.mp (hg _ (Multiset.mem_singleton_self _)),rfl⟩
    · exact Or.inr ⟨p.base, p.closedWalk G hg, p.isCycle_closedWalk hg hs hl,
        (p.edges_closedWalk G hg).symm⟩
  · rintro (⟨x,y,hxy,rfl⟩ | ⟨x,c,hc,rfl⟩)
    · exact GoodPiece.edge hxy.ne
    · exact goodPiece_of_isCycle hc

/-- Intrinsic edge simplicity: no good piece traverses an edge twice. -/
theorem GoodPiece.nodup (h : GoodPiece M) : M.Nodup := by
  have hg : ∀ e ∈ M, e ∈ (⊤ : SimpleGraph V).edgeSet := by
    intro e he
    simpa using h.not_isDiag he
  obtain ⟨x,y,_,rfl⟩ | ⟨x,c,hc,rfl⟩ := (goodPiece_iff_edge_or_cycle hg).mp h
  · simp
  · exact Multiset.coe_nodup.mpr hc.isTrail.edges_nodup

/-- A good multiset can be used alone without loss in passage to its finset. -/
theorem GoodPiece.packs [DecidableEq V] (h : GoodPiece M) : Packs M.toFinset 1 := by
  apply GoodPiece.packs_val
  rwa [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr h.nodup]

open scoped Classical in
/-- A simple cycle pays for its edge finset in one unit. -/
theorem packs_of_isCycle {G : SimpleGraph V} {x : V} {c : G.Walk x x} (hc : c.IsCycle) :
    Packs c.edges.toFinset 1 := (goodPiece_of_isCycle hc).packs

/- ## Realization of subgraph decompositions -/

/-- Definitionally the predicate `Erdos184.IsCycleOrEdge` of `Submission.Spec`.
Use the graph on the member's own vertex type, **not** the spanning coercion. -/
def CycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

open scoped Classical in
/-- Degrees on the cycle's own vertex type are exactly two. -/
theorem cycleOrEdge_toSubgraph {G : SimpleGraph V} {x : V} {c : G.Walk x x}
    [Fintype c.toSubgraph.verts] (hc : c.IsCycle) : CycleOrEdge c.toSubgraph.coe := by
  classical
  refine Or.inl ⟨c.toSubgraph_connected.coe, ?_⟩
  intro v
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hc.ncard_neighborSet_toSubgraph_eq_two (c.mem_verts_toSubgraph.mp v.property)

open scoped Classical in
/-- Count a subgraph's edges intrinsically or in the host: forgetting the
vertex subtype is injective on unordered pairs. -/
theorem card_edgeFinset_coe {G : SimpleGraph V} (H : G.Subgraph) [Fintype H.verts] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := calc
  _ = H.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
  _ = (Sym2.map ((↑) : H.verts → V) '' H.coe.edgeSet).ncard :=
    (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
  _ = _ := by rw [H.image_coe_edgeSet_coe]

open scoped Classical in
/-- Even in an infinite host, one good piece has a realization on a finite
vertex type with *exactly* its ambient edges. -/
theorem GoodPiece.exists_finite_subgraph {G : SimpleGraph V} (h : GoodPiece M)
    (hg : ∀ e ∈ M, e ∈ G.edgeSet) :
    ∃ (H : G.Subgraph) (I : Fintype H.verts), @CycleOrEdge _ I H.coe ∧
      H.edgeSet = {e | e ∈ M} := by
  classical
  obtain ⟨x,y,hxy,rfl⟩ | ⟨x,c,hc,rfl⟩ := (goodPiece_iff_edge_or_cycle hg).mp h
  · have hf : (G.subgraphOfAdj hxy).verts.Finite := by
      rw [subgraphOfAdj_verts]
      exact (Set.finite_singleton y).insert x
    let _ := hf.fintype
    refine ⟨G.subgraphOfAdj hxy, hf.fintype, Or.inr ?_, ?_⟩
    · calc _ = (G.subgraphOfAdj hxy).edgeSet.ncard := card_edgeFinset_coe _
           _ = 1 := by rw [edgeSet_subgraphOfAdj, Set.ncard_singleton]
    · ext e; simp
  · have hf : c.toSubgraph.verts.Finite := c.verts_toSubgraph ▸ c.support.finite_toSet
    let _ := hf.fintype
    exact ⟨c.toSubgraph, hf.fintype, cycleOrEdge_toSubgraph hc,
      Set.ext fun _ => c.mem_edges_toSubgraph⟩

open scoped Classical in
/-- Finite-host version, using the ambient instance on the subgraph vertices. -/
theorem GoodPiece.exists_subgraph [Fintype V] {G : SimpleGraph V} (h : GoodPiece M)
    (hg : ∀ e ∈ M, e ∈ G.edgeSet) :
    ∃ H : G.Subgraph, CycleOrEdge H.coe ∧ H.edgeSet = {e | e ∈ M} := by
  obtain ⟨H, I, hp, he⟩ := h.exists_finite_subgraph hg
  refine ⟨H, ?_, he⟩
  convert! hp using 1

open scoped Classical in
private theorem realize_list [Fintype V] {G : SimpleGraph V} (Q : List (Multiset (Sym2 V)))
    (hq : ∀ M ∈ Q, GoodPiece M) (hn : Q.sum.Nodup) (hg : ∀ e ∈ Q.sum, e ∈ G.edgeSet) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, CycleOrEdge H.coe) ∧
      (D : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      (⋃ H ∈ D, H.edgeSet) = {e | e ∈ Q.sum} ∧ D.card ≤ Q.length := by
  classical
  induction Q with
  | nil => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | cons M Q ih =>
    simp only [List.sum_cons, Multiset.nodup_add] at hn
    simp only [List.sum_cons, Multiset.mem_add] at hg
    obtain ⟨H, hp, hH⟩ := (hq M (List.mem_cons_self ..)).exists_subgraph
      (fun e he => hg e (Or.inl he))
    obtain ⟨D, hD, hd, hu, hlen⟩ := ih (fun m hm => hq m (List.mem_cons_of_mem _ hm))
      hn.2.1 (fun e he => hg e (Or.inr he))
    refine ⟨insert H D, ?_, ?_, ?_, (Finset.card_insert_le ..).trans (Nat.succ_le_succ hlen)⟩
    · exact fun J hJ => (Finset.mem_insert.mp hJ).elim (fun h => h ▸ hp) (hD J)
    · rw [Finset.coe_insert]
      apply hd.insert
      intro J hJ _
      refine Set.disjoint_left.mpr fun e heH heJ => ?_
      have he : e ∈ ⋃ J ∈ D, Subgraph.edgeSet J := Set.mem_iUnion₂.mpr ⟨J, hJ, heJ⟩
      rw [hu] at he
      rw [hH] at heH
      exact Multiset.disjoint_left.mp hn.2.2 heH he
    · change (⋃ J ∈ (↑(insert H D) : Set G.Subgraph), J.edgeSet) = _
      rw [Finset.coe_insert, Set.biUnion_insert]
      change H.edgeSet ∪ (⋃ J ∈ D, J.edgeSet) = _
      rw [hH, hu]
      ext e; simp

open scoped Classical in
/-- Realize a partial packing inside `G`; its union is exactly `E`. -/
theorem Packs.exists_subgraphs [Fintype V] {G : SimpleGraph V} (h : Packs E k)
    (hg : (E : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, CycleOrEdge H.coe) ∧
      (D : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      (⋃ H ∈ D, H.edgeSet) = (E : Set (Sym2 V)) ∧ D.card ≤ k := by
  obtain ⟨Q, hq, he, hn⟩ := h
  obtain ⟨D, hm, hd, hu, hlen⟩ := realize_list Q hq (he ▸ E.nodup)
    (fun e he' => hg (he ▸ he' : e ∈ E.val))
  rw [he] at hu
  exact ⟨D, hm, hd, hu, hlen.trans hn⟩

open scoped Classical in
/-- A `Packs` certificate for the whole graph gives an actual finite subgraph
decomposition in the sense of Spec, at the same budget. -/
theorem Packs.exists_decomposition [Fintype V] {G : SimpleGraph V} (h : Packs G.edgeFinset k) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, CycleOrEdge H.coe) ∧ IsDecomposition G D ∧ D.card ≤ k := by
  obtain ⟨D, hp, hd, hu, hn⟩ := h.exists_subgraphs (G := G) (by simp)
  exact ⟨D, hp, ⟨hd, hu.trans G.coe_edgeFinset⟩, hn⟩

/- ## Removing long cycles -/

/-- Pull a circumference bound back along an injective graph homomorphism. -/
theorem NoLongCycles.of_injective_hom {G : SimpleGraph V} {J : SimpleGraph W} {t : ℕ}
    (h : NoLongCycles G t) (f : J →g G) (hf : Function.Injective f) : NoLongCycles J t := by
  intro x p hp
  simpa using h (p.map f) (hp.map hf)

theorem NoLongCycles.of_le {G H : SimpleGraph V} {t : ℕ} (h : NoLongCycles G t) (hHG : H ≤ G) :
    NoLongCycles H t := h.of_injective_hom (.ofLE hHG) Function.injective_id

theorem NoLongCycles.mono {G : SimpleGraph V} {s t : ℕ} (h : NoLongCycles G s) (hst : s ≤ t) :
    NoLongCycles G t := fun _ p hp => (h p hp).trans_le hst

/-- A bag with assigned host edges also inherits the circumference bound. -/
theorem NoLongCycles.pieceGraph {G : SimpleGraph V} {t : ℕ} (h : NoLongCycles G t) (P : Finset V)
    (hg : (E : Set (Sym2 V)) ⊆ G.edgeSet) : NoLongCycles (pieceGraph P E) t :=
  h.of_injective_hom ⟨Subtype.val, fun hxy => G.mem_edgeSet.mp (hg hxy.1)⟩ Subtype.val_injective

open scoped Classical in
/-- More precisely than a bound by the original edge count, the removed cycles
can be charged against *only the edges lost*. The proof removes the whole edge
finset of a cycle before recurring on a strict decrease in the edge count. -/
theorem exists_strip_long_cycles_add [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    ∃ H ≤ G, ∃ cost : ℕ, Packs (G.edgeFinset \ H.edgeFinset) cost ∧
      t * cost + H.edgeFinset.card ≤ G.edgeFinset.card ∧ NoLongCycles H t := by
  classical
  by_cases hdone : NoLongCycles G t
  · exact ⟨G, le_rfl, 0, by simp, by simp, hdone⟩
  have hbad : ∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ t ≤ c.length := by
    by_contra! h
    exact hdone (fun _ c hc => h _ c hc)
  obtain ⟨x, c, hc, ht⟩ := hbad
  let C := c.edges.toFinset
  have hC : C ⊆ G.edgeFinset := fun _ he =>
    mem_edgeFinset.mpr (c.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hlen : C.card = c.length := (List.toFinset_card_of_nodup hc.isTrail.edges_nodup).trans
    c.length_edges
  let J := G.deleteEdges (C : Set (Sym2 V))
  let _ : DecidableRel J.Adj := fun a b => Classical.propDecidable (J.Adj a b)
  have hJG : J ≤ G := deleteEdges_le _
  have hJ : J.edgeFinset = G.edgeFinset \ C := edgeFinset_deleteEdges _
  have hcount : J.edgeFinset.card + c.length = G.edgeFinset.card := by
    rw [hJ, ← hlen]; exact Finset.card_sdiff_add_card_eq_card hC
  have hlt : J.edgeFinset.card < G.edgeFinset.card := by
    have := hc.three_le_length
    omega
  obtain ⟨H, hHJ, cost, hpack, hcharge, hn⟩ := exists_strip_long_cycles_add J t
  have hfirst : Packs (G.edgeFinset \ J.edgeFinset) 1 := by
    rw [hJ, sdiff_sdiff_eq_self hC]
    exact packs_of_isCycle hc
  refine ⟨H, hHJ.trans hJG, 1 + cost, hfirst.sdiff_trans hpack (edgeFinset_mono hJG)
    (edgeFinset_mono hHJ), ?_, hn⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega
termination_by G.edgeFinset.card
decreasing_by exact hlt

open scoped Classical in
/-- Strip until every surviving cycle has length strictly less than `t`.
There is no positivity hypothesis on `t`, nor any lower bound on graph order. -/
theorem exists_strip_long_cycles [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    ∃ H ≤ G, ∃ cost : ℕ, Packs (G.edgeFinset \ H.edgeFinset) cost ∧
      t * cost ≤ G.edgeFinset.card ∧ NoLongCycles H t := by
  obtain ⟨H, hH, cost, hp, hc, hn⟩ := exists_strip_long_cycles_add G t
  exact ⟨H, hH, cost, hp, by omega, hn⟩

open scoped Classical in
/-- It suffices to pack a short-cycle residual if the stripping cost is
budgeted separately. -/
theorem packs_of_short_residual [Fintype V] (G : SimpleGraph V) {t k : ℕ} (ht : 0 < t)
    (h : ∀ H ≤ G, NoLongCycles H t → Packs H.edgeFinset k) :
    Packs G.edgeFinset (G.edgeFinset.card / t + k) := by
  obtain ⟨H, hHG, cost, hp, hc, hn⟩ := exists_strip_long_cycles G t
  apply (hp.sdiff_union (h H hHG hn) (edgeFinset_mono hHG)).mono
  exact Nat.add_le_add_right ((Nat.le_div_iff_mul_le ht).mpr (by rwa [Nat.mul_comm])) _

end EG184
