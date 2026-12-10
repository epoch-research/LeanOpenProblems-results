import Submission.Global
import Submission.DRC
import Submission.Routing
import Submission.Capped
import Submission.Twins
import Submission.Payment
import Submission.Local

/-!
# Uniform subgraph decomposition bound

`linear_bound` combines fractional retirement and the degree-potential argument, and realizes
all the parts of the resulting edge partition as subgraphs on their own vertex sets.

* `Rotation` finds a set of possible path ends lying on one cycle and having a small closed
  neighborhood. In `Global`, either that cycle pays for its deletion from a summable
  degree potential, or many of those ends have high degree relative to the neighborhood's
  order. Retiring a positive fraction of the high vertices there suffices.
* `DRC` uses finite averaging to find classes of high vertices with common witnesses and
  many pairwise common neighbors. `Routing` stores short transitions between the classes
  in a small vertex set, putting only a controlled number of exceptional edges aside.
* `PathPartition` and `Capped` partition the bulk into paths and close eligible intervals,
  capping the load at their ends. `Twins` covers the exceptional edges via short path
  pairings. `Payment` uses the protected witnesses to settle the deferred boundary edges.
  `Local` collects the costs and bounds the number of vertices not retired.
-/
noncomputable section
open SimpleGraph
namespace EG
universe u

open Classical in
private lemma coe_card {V : Type*} [Fintype V] {G : SimpleGraph V} (H : G.Subgraph) :
    H.edgeSet.ncard = H.coe.edgeFinset.card := by
  rw [← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  exact Set.ncard_eq_toFinset_card' _

open Classical in
private def Shape {V : Type*} [Fintype V] {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1

private lemma good_rep {V : Type*} [Fintype V] {G : SimpleGraph V} {s : ES V}
    (h : Good G s) : ∃ H : G.Subgraph, Shape H ∧ H.edgeSet = (s : Set (Sym2 V)) := by
  classical
  obtain ⟨v,c,hc,rfl⟩ | ⟨e,he,rfl⟩ := h
  · refine ⟨c.toSubgraph, .inl ⟨c.toSubgraph_connected.coe, ?_⟩, ?_⟩
    · intro x
      rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
      exact hc.ncard_neighborSet_toSubgraph_eq_two (c.mem_verts_toSubgraph.mp x.property)
    · rw [c.edgeSet_toSubgraph]
      ext e; exact List.mem_toFinset.symm
  · induction e using Sym2.ind with | h x y =>
      have hxy : G.Adj x y := he
      refine ⟨G.subgraphOfAdj hxy, .inr ?_, by simp [edgeSet_subgraphOfAdj]⟩
      rw [← coe_card, edgeSet_subgraphOfAdj, Set.ncard_singleton]

private lemma realize {V : Type*} [Fintype V] {G : SimpleGraph V} (P : Pack G)
    (hp : P.used = GEdges G) : ∃ D : Finset G.Subgraph, (∀ H ∈ D, Shape H) ∧
      IsDecomposition G D ∧ D.card ≤ P.parts.card := by
  classical
  let rep (s : ES V) : G.Subgraph := if h : s ∈ P.parts then (good_rep (P.good _ h)).choose else ⊥
  have hr (s) (hs : s ∈ P.parts) : Shape (rep s) ∧ (rep s).edgeSet = (s : Set (Sym2 V)) := by
    simpa only [rep, dif_pos hs] using (good_rep (P.good _ hs)).choose_spec
  refine ⟨P.parts.image rep, ?_, ⟨?_, ?_⟩, Finset.card_image_le⟩
  · intro H hH
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hH
    exact (hr s hs).1
  · intro H hH J hJ hne
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hJ
    change Disjoint (rep s).edgeSet (rep t).edgeSet
    rw [(hr s hs).2,(hr t ht).2,Finset.disjoint_coe]
    exact P.sep hs ht fun eq => hne (congrArg rep eq)
  · ext e
    simp only [Set.mem_iUnion, Finset.mem_image]
    constructor
    · rintro ⟨H,⟨s,hs,rfl⟩,he⟩
      rw [(hr s hs).2] at he
      exact Pack.mem_edges (P := P) (Pack.mem_used.mpr ⟨s,hs,he⟩)
    · intro he
      have hmem : e ∈ P.used := hp ▸ mem_edgeFinset.mpr he
      obtain ⟨s,hs,he'⟩ := Pack.mem_used.mp hmem
      exact ⟨rep s,⟨s,hs,rfl⟩,(hr s hs).2.symm ▸ he'⟩

open Classical in
/-- Every finite simple graph has a partition into at most a constant times its number of
vertices many subgraphs, each of which is a cycle or has a single edge. -/
theorem linear_bound : ∃ K : ℝ, 0 < K ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ (D.card : ℝ) ≤ K * (Fintype.card V : ℝ) := by
  obtain ⟨_, _, fr⟩ := local_from_claims exists_classes
    ⟨1024, fun T => exists_layout T⟩ cap_claim twin_claim pay_claim
  obtain ⟨K,hK,h⟩ := global_of_FR fr
  refine ⟨K,hK, ?_⟩
  intro V _ G
  obtain ⟨P,hc,hp⟩ := h G
  obtain ⟨D,hs,hd,hsize⟩ := realize P hc
  exact ⟨D,hs,hd,(Nat.cast_le.mpr hsize).trans hp⟩
end EG
