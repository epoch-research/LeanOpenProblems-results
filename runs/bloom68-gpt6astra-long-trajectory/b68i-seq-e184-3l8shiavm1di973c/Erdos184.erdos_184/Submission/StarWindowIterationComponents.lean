import Submission.StarWindowPayment
import Submission.EvenGraphReduction

/-!
# Exact assembly on actual connected components

Component subtypes are mapped injectively into the unchanged ambient labels.
The resulting union is an exact pairwise edge-disjoint partition. Its bill is
at most the sum of the component bills; the potential has the same exact sum.
-/

set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

open SimpleGraph PhysicalGraph StarWindowPotential
open scoped Classical

namespace StarWindowIteration

variable {V U : Type*} {G : SimpleGraph V} {H : SimpleGraph U}

/-- An injective graph homomorphism changes only the labels of a piece. -/
noncomputable def mapPieceIso (f : G →g H) (hf : Function.Injective f) (A : G.Subgraph) :
    A.coe ≃g (A.map f).coe where
  toEquiv := Equiv.Set.image f A.verts hf
  map_rel_iff' := by
    intro a b
    change (Relation.Map A.Adj f f (f a) (f b)) ↔ A.Adj a b
    constructor
    · rintro ⟨x, y, hxy, hx, hy⟩
      have hxa := hf hx
      have hyb := hf hy
      simpa only [hxa, hyb] using hxy
    · intro hab
      exact ⟨a, b, hab, rfl, rfl⟩

lemma mapPiece_cycle [Fintype V] [Fintype U] (f : G →g H) (hf : Function.Injective f)
    (A : G.Subgraph) (ha : IsCycle A.coe) : IsCycle (A.map f).coe := by
  let e := mapPieceIso f hf A
  refine ⟨e.connected_iff.mp ha.1, ?_⟩
  intro v
  obtain ⟨u, rfl⟩ := e.surjective v
  rw [e.degree_eq]
  convert ha.2 u using 1; congr!

variable [Fintype V]

/-- Injectively return a component piece to its original physical labels. -/
noncomputable def componentPiece (c : G.ConnectedComponent) (A : c.toSimpleGraph.Subgraph) :
    G.Subgraph := A.map c.toSimpleGraph_hom

lemma componentPiece_cycle (c : G.ConnectedComponent) (A : c.toSimpleGraph.Subgraph)
    (ha : IsCycle A.coe) : IsCycle (componentPiece c A).coe :=
  mapPiece_cycle c.toSimpleGraph_hom Subtype.val_injective A ha

lemma componentPiece_vertex (c : G.ConnectedComponent) (A : c.toSimpleGraph.Subgraph)
    {v : V} (hv : v ∈ (componentPiece c A).verts) : v ∈ c := by
  obtain ⟨w, _, rfl⟩ := hv
  exact w.property

lemma componentPiece_disjoint (c : G.ConnectedComponent) {A B : c.toSimpleGraph.Subgraph}
    (hd : Disjoint A.edgeSet B.edgeSet) :
    Disjoint (componentPiece c A).edgeSet (componentPiece c B).edgeSet := by
  apply Set.disjoint_left.mpr
  rintro e heA heB
  rw [componentPiece, Subgraph.edgeSet_map] at heA heB
  obtain ⟨a, ha, hea⟩ := heA
  obtain ⟨b, hb, heb⟩ := heB
  have heq : a = b := Sym2.map.injective Subtype.val_injective (hea.trans heb.symm)
  exact Set.disjoint_left.mp hd (heq ▸ ha) hb

lemma different_componentPieces_disjoint {c d : G.ConnectedComponent} (hne : c ≠ d)
    (A : c.toSimpleGraph.Subgraph) (B : d.toSimpleGraph.Subgraph) :
    Disjoint (componentPiece c A).edgeSet (componentPiece d B).edgeSet := by
  apply Set.disjoint_left.mpr
  intro e heA heB
  induction e using Sym2.inductionOn with
  | _ v w =>
    have hvA := componentPiece_vertex c A ((componentPiece c A).edge_vert (Subgraph.mem_edgeSet.mp heA))
    have hvB := componentPiece_vertex d B ((componentPiece d B).edge_vert (Subgraph.mem_edgeSet.mp heB))
    exact hne (ConnectedComponent.eq_of_common_vertex hvA hvB)

/-- Union of the actual component families after returning to ambient labels. -/
noncomputable def componentFamily
    (D : (c : G.ConnectedComponent) → Finset c.toSimpleGraph.Subgraph) : Finset G.Subgraph :=
  Finset.univ.biUnion fun c => (D c).image (componentPiece c)

@[simp] lemma mem_componentFamily
    (D : (c : G.ConnectedComponent) → Finset c.toSimpleGraph.Subgraph) (A : G.Subgraph) :
    A ∈ componentFamily D ↔ ∃ c, ∃ B ∈ D c, componentPiece c B = A := by
  simp only [componentFamily, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]

lemma componentFamily_card_le
    (D : (c : G.ConnectedComponent) → Finset c.toSimpleGraph.Subgraph) :
    (componentFamily D).card ≤ ∑ c, (D c).card := by
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro c _
  exact Finset.card_image_le

lemma componentFamily_cycle
    (D : (c : G.ConnectedComponent) → Finset c.toSimpleGraph.Subgraph)
    (hc : ∀ c, ∀ A ∈ D c, IsCycle A.coe) :
    ∀ A ∈ componentFamily D, IsCycle A.coe := by
  intro A hA
  obtain ⟨c, B, hB, rfl⟩ := (mem_componentFamily D A).mp hA
  exact componentPiece_cycle c B (hc c B hB)

/-- All cross-component disjointness and exact coverage are proved. -/
lemma componentFamily_decomposition
    (D : (c : G.ConnectedComponent) → Finset c.toSimpleGraph.Subgraph)
    (hd : ∀ c, IsDecomposition c.toSimpleGraph (D c)) :
    IsDecomposition G (componentFamily D) := by
  constructor
  · intro A hA B hB hne
    obtain ⟨c, A', hA', rfl⟩ := (mem_componentFamily D A).mp hA
    obtain ⟨d, B', hB', rfl⟩ := (mem_componentFamily D B).mp hB
    by_cases hcd : c = d
    · subst d
      exact componentPiece_disjoint c ((hd c).1 hA' hB'
        (fun heq => hne (congrArg (componentPiece c) heq)))
    · exact different_componentPieces_disjoint hcd A' B'
  · apply Set.Subset.antisymm
    · intro e he
      obtain ⟨A, _, heA⟩ := Set.mem_iUnion₂.mp he
      exact A.edgeSet_subset heA
    · intro e he
      induction e using Sym2.inductionOn with
      | _ v w =>
        have hvw : G.Adj v w := G.mem_edgeSet.mp he
        let c := G.connectedComponentMk v
        have hv : v ∈ c := rfl
        have hw : w ∈ c := c.mem_supp_of_adj_mem_supp hv hvw
        have hec : s(⟨v, hv⟩, ⟨w, hw⟩) ∈ c.toSimpleGraph.edgeSet := c.toSimpleGraph.mem_edgeSet.mpr hvw
        rw [← (hd c).2] at hec
        obtain ⟨A, hA, heA⟩ := Set.mem_iUnion₂.mp hec
        apply Set.mem_iUnion₂.mpr
        refine ⟨componentPiece c A, (mem_componentFamily D _).mpr ⟨c, A, hA, rfl⟩, ?_⟩
        change s(v, w) ∈ (A.map c.toSimpleGraph_hom).edgeSet
        rw [Subgraph.edgeSet_map]
        exact ⟨s(⟨v, hv⟩, ⟨w, hw⟩), heA, rfl⟩

lemma component_edges_le (G : SimpleGraph V) (c : G.ConnectedComponent) :
    c.toSimpleGraph.edgeFinset.card ≤ G.edgeFinset.card := by
  have h := G.map_edgeFinset_induce (s := c.supp)
  have hc : (G.induce c.supp).edgeFinset.card ≤ G.edgeFinset.card := by
    rw [← Finset.card_map (Function.Embedding.subtype (· ∈ c.supp)).sym2Map]
    rw [h]
    exact Finset.card_le_card Finset.inter_subset_left
  convert hc using 1; congr!

/-- The exact component sum converts local potential bills to a global bill. -/
theorem assemble_component_bills (Λ A : ℝ) (G : SimpleGraph V)
    (h : ∀ c : G.ConnectedComponent, ∃ D : Finset c.toSimpleGraph.Subgraph,
      (∀ B ∈ D, IsCycle B.coe) ∧ IsDecomposition c.toSimpleGraph D ∧
      (D.card : ℝ) ≤ A * PhiLambda Λ c.toSimpleGraph) :
    ∃ D : Finset G.Subgraph, (∀ B ∈ D, IsCycle B.coe) ∧ IsDecomposition G D ∧
      (D.card : ℝ) ≤ A * PhiLambda Λ G := by
  choose D hc hd hb using h
  refine ⟨componentFamily D, componentFamily_cycle D hc, componentFamily_decomposition D hd, ?_⟩
  calc
    ((componentFamily D).card : ℝ) ≤ ∑ c : G.ConnectedComponent, ((D c).card : ℝ) := by
      exact_mod_cast componentFamily_card_le D
    _ ≤ ∑ c : G.ConnectedComponent, A * PhiLambda Λ c.toSimpleGraph :=
      Finset.sum_le_sum fun c _ => hb c
    _ = A * PhiLambda Λ G := by rw [← Finset.mul_sum, ← PhiLambda_components]

end StarWindowIteration
