import Submission.Cost
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition

/-!
## From edge sets to subgraphs

The vertex set of the subgraph associated with a cycle is the support of its
walk, so it contains no isolated vertices. For both kinds of pieces we track
the edge sets in the original vertex type.
-/
namespace EG
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] {P : ES V} {G : SimpleGraph V} {A : Finset V}

lemma Line.walk {a b : V} (l : Line a b A P) (sub : (P : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∃ w : G.Walk a b, w.IsPath ∧ w.support.toFinset = A ∧ w.edges.toFinset = P := by
  induction l with
  | nil => exact ⟨.nil,.nil,by simp⟩
  | @cons a x b A P h p ih =>
    have e : G.Adj a x := (G.mem_edgeSet).mp (sub (mem_insert_self ..))
    obtain ⟨w,pw,hw,he⟩ := ih fun _ he => sub (mem_insert_of_mem he)
    have no : a ∉ w.support := fun ha => h (hw ▸ List.mem_toFinset.mpr ha)
    exact ⟨.cons e w,pw.cons no,by simp [hw,he]⟩

lemma Circuit.walk (c : Circuit A P) (sub : (P : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∃ a, ∃ w : G.Walk a a, w.IsCycle ∧ w.toSubgraph.edgeSet = (P : Set (Sym2 V)) := by
  cases c with
  | @close a b P p h =>
    obtain ⟨w,pw,_,he⟩ := p.rev.walk (G := G) (fun _ he => sub (mem_insert_of_mem he))
    have e : G.Adj a b := (G.mem_edgeSet).mp (sub (mem_insert_self ..))
    refine ⟨a,.cons e w, (Walk.cons_isCycle_iff ..).mpr ⟨pw,?_⟩,?_⟩
    · intro h'
      exact p.outside h (he ▸ List.mem_toFinset.mpr h')
    · ext i
      rw [Walk.mem_edges_toSubgraph,Walk.edges_cons,← he]
      simp

variable [Fintype V]

open scoped Classical in
omit [DecidableEq V] in
lemma walk_regular {a : V} {w : G.Walk a a} (hw : w.IsCycle) :
    w.toSubgraph.coe.IsRegularOfDegree 2 := by
  intro z
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hw.ncard_neighborSet_toSubgraph_eq_two (w.mem_verts_toSubgraph.mp z.property)

open scoped Classical in
omit [DecidableEq V] in
lemma one_edge {a b : V} (h : G.Adj a b) : (G.subgraphOfAdj h).coe.edgeFinset.card = 1 := by
  let H := G.subgraphOfAdj h
  have eq : H.coe.edgeSet.ncard = H.edgeSet.ncard := by
    rw [← H.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
      (Sym2.map.injective Subtype.val_injective)]
  rw [edgeFinset_card,Set.fintypeCard_eq_ncard,eq,edgeSet_subgraphOfAdj,Set.ncard_singleton]

open scoped Classical in
lemma Pack.subgraphs {k : ℕ} (p : Pack P k) (sub : (P : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H => H.edgeSet) ∧
      (⋃ H ∈ D, H.edgeSet) = (P : Set (Sym2 V)) ∧ D.card ≤ k := by
  induction p with
  | empty => exact ⟨∅,by simp⟩
  | edge e =>
    induction e with | _ a b =>
      have h : G.Adj a b := (G.mem_edgeSet).mp (sub (mem_singleton_self ..))
      refine ⟨{G.subgraphOfAdj h},?_,by simp, by simp, by simp⟩
      intro H he
      rw [mem_singleton.mp he]
      exact .inr (one_edge h)
  | cycle c =>
    obtain ⟨a,w,hw,he⟩ := c.walk sub
    refine ⟨{w.toSubgraph},?_,by simp,by simpa only [mem_singleton, Set.iUnion_iUnion_eq_left] using he,
      by simp⟩
    intro H h
    rw [mem_singleton.mp h]
    exact .inl ⟨w.toSubgraph_connected.coe, walk_regular hw⟩
  | @add E F k l p q d ih ik =>
    obtain ⟨D,hD,dD,sD,kD⟩ := ih fun _ h => sub (mem_union_left _ h)
    obtain ⟨J,hJ,dJ,sJ,kJ⟩ := ik fun _ h => sub (mem_union_right _ h)
    refine ⟨D ∪ J, ?_, ?_, ?_, (card_union_le ..).trans (Nat.add_le_add kD kJ)⟩
    · intro H h
      exact (mem_union.mp h).elim (hD H) (hJ H)
    · rw [coe_union]
      apply dD.union dJ
      intro H h K k _
      have dis := disjoint_coe.mpr d
      rw [← sD,← sJ] at dis
      exact dis.mono (Set.subset_biUnion_of_mem h) (Set.subset_biUnion_of_mem k)
    · rw [coe_union]
      simpa only [mem_union, Set.mem_union, mem_coe] using
        (Set.biUnion_union (D : Set G.Subgraph) (J : Set G.Subgraph) (fun H => H.edgeSet)).trans
          (congrArg₂ (· ∪ ·) sD sJ)

open scoped Classical in
/-- Get a decomposition in the notation of the problem. -/
theorem translate (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ cost G.edgeFinset := by
  obtain ⟨D,h,d,s,k⟩ := (pack_cost G.edgeFinset).subgraphs (G := G) (by rw [coe_edgeFinset])
  rw [coe_edgeFinset] at s
  exact ⟨D,h,⟨d,s⟩,k⟩

open scoped Classical in
omit [DecidableEq V] in
lemma graph_on (G : SimpleGraph V) : On G.edgeFinset univ :=
  fun _ _ e => ⟨mem_univ _,mem_univ _,((G.mem_edgeSet).mp (mem_edgeFinset.mp e)).ne⟩
end EG
