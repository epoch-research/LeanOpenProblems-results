import FormalConjecturesUtil
import Submission.EdgeDecomposition23
import Submission.InitialDeletion23

/-!
# Singleton original-edge families for initial deletion

Construct the initial paid pieces as actual subgraphs of the original graph, with singleton
edge sets, exact physical coverage, pairwise edge disjointness, and exact cardinality. This
bridges the exceptional-edge budget to the native finite-family decomposition ledger.
-/

namespace InitialDeletion23

universe u

variable {V : Type u} [Fintype V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

open scoped Classical in
/-- A specified set of original edges has a canonical singleton-edge family in the original
ambient graph. The coverage is exactly `E`, not all edges of `G`. -/
theorem exists_singleton_family (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H => H.edgeSet) ∧
      (⋃ H ∈ D, H.edgeSet) = (E : Set (Sym2 V)) ∧ D.card = E.card := by
  classical
  let f : {e // e ∈ E} → G.Subgraph := fun e =>
    SimpleGraph.Subgraph.ofEdge ⟨e.1, G.mem_edgeFinset.mp (hE e.2)⟩
  let D := E.attach.image f
  have hf : Function.Injective f := by
    intro e e' he
    apply Subtype.ext
    exact congrArg (fun z : G.edgeSet => z.val) (SimpleGraph.Subgraph.ofEdge_injective he)
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro H hH
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hH
    exact SimpleGraph.Subgraph.card_edgeFinset_coe_ofEdge _
  · intro H hH K hK hne
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp hK
    change Disjoint (f e).edgeSet (f e').edgeSet
    simp only [f, SimpleGraph.Subgraph.edgeSet_ofEdge]
    exact Set.disjoint_singleton.mpr (fun h => hne (congrArg f (Subtype.ext h)))
  · ext e
    simp only [Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨H, hH, he⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hH
      have heq : e = a.1 := by simpa only [f, SimpleGraph.Subgraph.edgeSet_ofEdge,
        Set.mem_singleton_iff] using he
      exact heq ▸ a.2
    · intro he
      let a : {e // e ∈ E} := ⟨e, he⟩
      refine ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩, ?_⟩
      simp [f, a]
  · rw [Finset.card_image_of_injective _ hf, Finset.card_attach]

variable [DecidableEq V] (S : SimpleGraph V) [DecidableRel S.Adj]

open scoped Classical in
/-- The paid family in the original ambient graph has exactly one piece per paid edge. -/
theorem exists_paid_singleton_family (low bad : Finset V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H => H.edgeSet) ∧
      (⋃ H ∈ D, H.edgeSet) = (paid G S low bad).edgeSet ∧
      D.card = (paid G S low bad).edgeFinset.card := by
  simpa only [SimpleGraph.coe_edgeFinset] using exists_singleton_family G
    (paid G S low bad).edgeFinset (SimpleGraph.edgeFinset_mono (paid_le G S low bad))

open scoped Classical in
/-- The initial paid family, its original-degree cost, and disjointness from both remaining
physical parts are supplied together for native final-ledger assembly. -/
theorem exists_initial_family (low bad : Finset V) (D₀ : ℕ)
    (hlow : ∀ v ∈ low, G.degree v ≤ D₀) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H => H.edgeSet) ∧
      (⋃ H ∈ D, H.edgeSet) = (paid G S low bad).edgeSet ∧
      D.card ≤ D₀ * Fintype.card V + ∑ v ∈ bad, G.degree v ∧
      (∀ H ∈ D, Disjoint H.edgeSet S.edgeSet ∧
        Disjoint H.edgeSet (eligible G S low bad).edgeSet) := by
  obtain ⟨D, hgood, hdis, hcov, hcard⟩ := exists_paid_singleton_family G S low bad
  refine ⟨D, hgood, hdis, hcov, hcard.le.trans (card_paid_le_cutoff G S low bad D₀ hlow), ?_⟩
  intro H hH
  have hsub : H.edgeSet ⊆ (paid G S low bad).edgeSet := by
    rw [← hcov]
    exact Set.subset_iUnion_of_subset H (Set.subset_iUnion_of_subset hH Set.Subset.rfl)
  have hsplit := pairwise_disjoint_edgeSet G S low bad
  exact ⟨hsplit.1.symm.mono_left hsub, hsplit.2.2.mono_left hsub⟩

open scoped Classical in
/-- The native local decomposition of the paid graph, also with the original-degree budget. -/
theorem exists_paid_decomposition (low bad : Finset V) (D₀ : ℕ)
    (hlow : ∀ v ∈ low, G.degree v ≤ D₀) :
    ∃ D : Finset (paid G S low bad).Subgraph,
      (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      SimpleGraph.IsDecomposition (paid G S low bad) D ∧
      D.card ≤ D₀ * Fintype.card V + ∑ v ∈ bad, G.degree v := by
  obtain ⟨D, hgood, hdec, hcard⟩ := SimpleGraph.exists_edge_decomposition (paid G S low bad)
  refine ⟨D, hgood, hdec, hcard.le.trans ?_⟩
  convert card_paid_le_cutoff G S low bad D₀ hlow using 1
  · rfl
  · congr 3
    exact Subsingleton.elim _ _

end InitialDeletion23
