import Submission.RouteSplice
import Submission.PackGraph
import Submission.Cost

/-! # A graph of low cycle/edge cost covering the internal edges -/
namespace Erdos184Aux
open SimpleGraph Finset
open scoped Classical

/-- Paths and routes as provided by `exists_long_paths_in` and `close_dense_paths`
produce a spanning subgraph of cost at most `6n` containing every internal edge.
The statement takes `X` as a finset and spells out its internal edge set to avoid
introducing a dependency on the path-family construction. -/
theorem cover_XX_from_routes {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V)
    {k : ℕ} (a b : Fin k → V) (p r : ∀ i, G.Walk (a i) (b i))
    (hk : k ≤ 2 * Fintype.card V)
    (hp : ∀ i, (p i).IsPath ∧ 1 < (p i).length ∧ ∀ v ∈ (p i).support, v ∈ X)
    (hpd : Pairwise (fun i j => Disjoint (p i).edgeSet (p j).edgeSet))
    (hun : ((G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ X) : Set (Sym2 V)) \
      ⋃ i, (p i).edgeSet).ncard ≤ 4 * Fintype.card V)
    (hrd : Pairwise (fun i j => Disjoint (r i).edgeSet (r j).edgeSet))
    (hrv : ∀ i z, z ∈ (r i).support → z ∈ X → z = a i ∨ z = b i)
    (hre : ∀ i e, e ∈ (r i).edgeSet → ¬ ∀ z ∈ e, z ∈ X) :
    ∃ J : SimpleGraph V, J ≤ G ∧
      (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → J.Adj x y) ∧ cost J ≤ 6 * Fintype.card V := by
  classical
  have hcross (i j) : Disjoint (p i).edgeSet (r j).edgeSet := by
    refine Set.disjoint_left.mpr (fun e he hr => hre j e hr ?_)
    intro z hz
    exact (hp i).2.2 _ (Walk.mem_support_of_mem_edges he hz)
  have hu : Pairwise (fun i j => Disjoint ((p i).edgeSet ∪ (r i).edgeSet)
                          ((p j).edgeSet ∪ (r j).edgeSet)) := by
    intro i j hij
    exact Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr ⟨hpd hij,hcross i j⟩,
       Set.disjoint_union_right.mpr ⟨(hcross j i).symm,hrd hij⟩⟩
  obtain ⟨D,S,hD,hdis,hcard,hcover,hshort,_⟩ := routed_path_packing a b p r
    (fun i => (hp i).1) (fun i z hzi hzr => hrv i z hzr ((hp i).2.2 z hzi)) hu
  have hs : S = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
    obtain ⟨i,hi,_⟩ := hshort e he
    exact (hp i).2.1.not_ge hi
  subst S
  simp only [coe_empty,Set.union_empty, card_empty,add_zero,Fintype.card_fin] at hcard hcover
  let T := G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ X)
  have hT : (T : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he => G.mem_edgeFinset.mp (mem_filter.mp he).1
  obtain ⟨J, hJ, hjT, E, hg, hd, hcost⟩ := graph_of_pack_and_required G T hT D
    (fun H hH => Or.inl (hD H hH)) hdis
  refine ⟨J, hJ, ?_, ?_⟩
  · intro x hx y hy hxy
    apply J.mem_edgeSet.mp
    apply hjT
    exact mem_filter.mpr ⟨G.mem_edgeFinset.mpr hxy, fun z hz =>
      (Sym2.mem_iff.mp hz).elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)⟩
  · have hsublin : (T : Set (Sym2 V)) \ (⋃ H ∈ D, H.edgeSet) ⊆ (T : Set (Sym2 V)) \ ⋃ i, (p i).edgeSet :=
      Set.sdiff_subset_sdiff_right (Set.iUnion_subset hcover)
    have hnum := (Set.ncard_le_ncard hsublin).trans hun
    calc
      cost J ≤ E.card := cost_le_of_decomp E (fun H hH => by unfold Good; convert! hg H hH) hd
      _ ≤ D.card + ((T : Set _) \ ⋃ H ∈ D, H.edgeSet).ncard := hcost
      _ ≤ 6 * Fintype.card V := by omega

end Erdos184Aux
