import Submission.PartOps
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition

/-! # From finite edge partitions to decompositions by subgraphs

The vertices of a cyclic part must be the vertices visited by the cycle, not all
vertices of the ambient graph. We use the subgraph of the walk with the prescribed
support. Its ambient edge set is exactly the original part.
-/

namespace EG

open Finset SimpleGraph

variable {V : Type*} [Fintype V]

open Classical in
/-- The edge finset of a simple graph has endpoints in `univ` and no loops. -/
theorem on_edgeFinset_univ (G : SimpleGraph V) : On G.edgeFinset univ := by
  intro x y he
  have ha : G.Adj x y := mem_edgeFinset.mp he
  exact ⟨mem_univ _, mem_univ _, ha.ne⟩

variable [DecidableEq V]

open Classical in
private theorem chain_of_pedges_subset (G : SimpleGraph V) (l : List V)
    (h : pedges l ⊆ G.edgeFinset) : l.IsChain G.Adj := by
  induction l with
  | nil => exact .nil
  | cons x t ih =>
    cases t with
    | nil => exact .singleton _
    | cons y t =>
      have step : pedges (x :: y :: t) = insert s(x,y) (pedges (y :: t)) := by simp [pedges]
      rw [step, insert_subset_iff] at h
      exact List.isChain_cons_cons.mpr ⟨mem_edgeFinset.mp h.1, ih h.2⟩

open Classical in
private theorem cycle_walk (G : SimpleGraph V) {x : V} {l : List V}
    (hn : (x :: l).Nodup) (hl : 2 ≤ l.length) (h : pedges (x :: (l ++ [x])) ⊆ G.edgeFinset) :
    ∃ p : G.Walk x x, p.IsCycle ∧ p.support = x :: (l ++ [x]) := by
  let L := (x :: l) ++ [x]
  have hne : L ≠ [] := List.cons_ne_nil x (l ++ [x])
  have chain : L.IsChain G.Adj := chain_of_pedges_subset G L h
  let w := Walk.ofSupport L hne chain
  have last : L.getLast hne = x := List.getLast_append_singleton (x :: l)
  let p : G.Walk x x := w.copy rfl last
  have hs : p.support = L := (w.support_copy (u' := x) rfl last).trans
    (Walk.support_ofSupport hne chain)
  have hlen : 3 ≤ p.length := by
    have := p.length_support
    simp only [hs, L, List.length_append, List.length_cons, List.length_nil] at this
    omega
  refine ⟨p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlen⟩, hs⟩
  rw [Walk.isPath_def, p.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)), hs]
  exact List.nodup_append_comm.mpr hn

omit [DecidableEq V] in
open Classical in
private theorem cycle_regular {G : SimpleGraph V} {x : V} {p : G.Walk x x} (h : p.IsCycle) :
    p.toSubgraph.coe.IsRegularOfDegree 2 := by
  intro v
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact h.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp v.property)

omit [DecidableEq V] in
open Classical in
private theorem card_coe_edgeFinset {G : SimpleGraph V} (H : G.Subgraph) :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  calc
    H.coe.edgeFinset.card = H.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
    _ = (Sym2.map ((↑) : H.verts → V) '' H.coe.edgeSet).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    _ = H.edgeSet.ncard := congrArg Set.ncard H.image_coe_edgeSet_coe

open Classical in
/-- Realize a good part by a cycle or a single-edge subgraph, with the specified edge set. -/
theorem Good.exists_subgraph (G : SimpleGraph V) {P : Edges V} (hP : Good P)
    (hPG : P ⊆ G.edgeFinset) : ∃ H : G.Subgraph, H.edgeSet = (P : Set (Sym2 V)) ∧
      ((H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) := by
  rcases hP with h1 | ⟨x, l, hn, hl, rfl⟩
  · obtain ⟨e, rfl⟩ := card_eq_one.mp h1
    induction e using Sym2.ind with | _ x y =>
      have ha : G.Adj x y := mem_edgeFinset.mp (hPG (mem_singleton_self _))
      exact ⟨G.subgraphOfAdj ha, by simp, Or.inr (by simp [card_coe_edgeFinset])⟩
  · obtain ⟨p, hc, hs⟩ := cycle_walk G hn hl hPG
    refine ⟨p.toSubgraph, ?_, Or.inl ⟨p.toSubgraph_connected.coe, cycle_regular hc⟩⟩
    ext e
    rw [p.mem_edges_toSubgraph]
    simp only [mem_coe, pedges, List.mem_toFinset, Walk.edges_eq_zipWith_support, hs]

open Classical in
/-- Convert the given bounded partition of all edges into a decomposition of `G`.
The cycle-or-edge condition is written out so this module does not depend on the conjecture. -/
theorem Parts.toDecomposition (G : SimpleGraph V) {k : ℝ} (h : Parts G.edgeFinset k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ (D.card : ℝ) ≤ k := by
  classical
  obtain ⟨S, hg, hd, hu, hk⟩ := h
  have realize (i : S) := (hg i i.property).exists_subgraph G
    (show i.val ⊆ G.edgeFinset from hu ▸ subset_biUnion_of_mem id i.property)
  choose f hf hgood using realize
  let D := S.attach.image f
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨i, _, rfl⟩ := mem_image.mp hH
    exact hgood i
  · intro H hH K hK hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hH
    obtain ⟨j, _, rfl⟩ := mem_image.mp hK
    have hne' : i.val ≠ j.val := fun hij => hne (congrArg f (Subtype.ext hij))
    change Disjoint (f i).edgeSet (f j).edgeSet
    rw [hf i, hf j]
    exact Finset.disjoint_coe.mpr (hd i.property j.property hne')
  · apply Set.Subset.antisymm
    · exact Set.iUnion₂_subset fun H _ => H.edgeSet_subset
    · intro e he
      have hm : e ∈ S.biUnion id := hu.symm ▸ mem_edgeFinset.mpr he
      obtain ⟨P, hP, heP⟩ := mem_biUnion.mp hm
      let i : S := ⟨P, hP⟩
      refine Set.mem_iUnion₂.mpr ⟨f i, mem_image_of_mem _ (mem_attach _ i), ?_⟩
      rw [hf i]
      exact heP
  · have hc : D.card ≤ S.card := by
      simpa only [card_attach] using (card_image_le (f := f) (s := S.attach))
    exact (Nat.cast_le.mpr hc).trans hk

attribute [-instance] Subgraph.coeFiniteAt in
open Classical in
/-- Version for the specification's predicate on an *abstract* finite simple graph.
When that predicate is applied to `H.coe`, its finite neighbor sets use the ordinary
subtype instance, not `Subgraph.coeFiniteAt`. Only the instance for regularity changes. -/
theorem Parts.toSpecDecomposition (G : SimpleGraph V) {k : ℝ} (h : Parts G.edgeFinset k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ (D.card : ℝ) ≤ k := by
  obtain ⟨D, hc, hd, hk⟩ := Parts.toDecomposition G h
  refine ⟨D, fun H hH => ?_, hd, hk⟩
  rcases hc H hH with ⟨hconn, hr⟩ | he
  · exact Or.inl ⟨hconn, by convert! hr using 1⟩
  · exact Or.inr he

end EG
