import Submission.Packing
import Submission.EvenReduce

/-! # Extending a decomposition on the even-degree part of a graph -/
namespace Erdos184Aux
open SimpleGraph Filter Finset
open scoped Classical

/-- View a subgraph of a smaller spanning graph as a subgraph of a larger one. -/
def pushSub {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) (S : H.Subgraph) : G.Subgraph :=
  { verts := S.verts
    Adj := S.Adj
    adj_sub := fun h ↦ hle (S.adj_sub h)
    edge_vert := S.edge_vert
    symm := S.symm }

/-- The good-piece predicate, stated here so this helper need not import Spec. -/
abbrev Good {U : Type*} [Fintype U] (G : SimpleGraph U) : Prop :=
  (G.Connected ∧ G.IsRegularOfDegree 2) ∨ G.edgeFinset.card = 1

lemma extend_decomposition {V : Type*} [Fintype V] (G : SimpleGraph V) (B : Finset (Sym2 V))
    (D : Finset (G.deleteEdges B).Subgraph) (hg : ∀ S ∈ D, Good S.coe)
    (hd : IsDecomposition (G.deleteEdges B) D) :
    ∃ E : Finset G.Subgraph, (∀ S ∈ E, Good S.coe) ∧ IsDecomposition G E ∧ E.card ≤ D.card + B.card := by
  classical
  let f := pushSub (G.deleteEdges_le B)
  let D' := D.image f
  have hd' : Set.PairwiseDisjoint (D' : Set G.Subgraph) (fun H ↦ H.edgeSet) := by
    intro X hX Y hY hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hY
    exact hd.1 hx hy (fun h ↦ hne (congrArg f h))
  obtain ⟨E, hE, hD, hC⟩ := Erdos184Prep.complete_packing D' hd'
  refine ⟨E, fun S hS ↦ ?_, hD, hC.trans (Nat.add_le_add Finset.card_image_le ?_)⟩
  · rcases hE S hS with hm | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
      exact hg x hx
    · exact Or.inr h
  · have hu : (⋃ H ∈ D', H.edgeSet) = (G.deleteEdges B).edgeSet := by
      rw [← hd.2]
      ext e
      constructor
      · rintro h
        obtain ⟨H, hH, he⟩ := Set.mem_iUnion₂.mp h
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hH
        exact Set.mem_iUnion₂.mpr ⟨x, hx, he⟩
      · rintro h
        obtain ⟨x, hx, he⟩ := Set.mem_iUnion₂.mp h
        exact Set.mem_iUnion₂.mpr ⟨f x, Finset.mem_image_of_mem _ hx, he⟩
    rw [hu, G.edgeSet_deleteEdges]
    have hs : G.edgeSet \ (G.edgeSet \ (B : Set (Sym2 V))) ⊆ B := by intro e he; simpa [he.1] using he.2
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hs

universe u
set_option maxHeartbeats 1000000 in
/-- It suffices to handle all-even-degree graphs with the same cost bound; the
sparse parity correction contributes at most one additional edge per vertex. -/
theorem of_even_bound {f : ℕ → ℝ} (hf : f =O[atTop] fun n : ℕ ↦ (n : ℝ))
    (h : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        (∀ v, Even (G.degree v)) → ∃ D : Finset G.Subgraph,
          (∀ S ∈ D, Good S.coe) ∧ IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V)) :
    ∃ g : ℕ → ℝ, (g =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ (D : Finset G.Subgraph),
        (∀ S ∈ D, Good S.coe) ∧ IsDecomposition G D ∧ (D.card : ℝ) ≤ g (Fintype.card V) := by
  classical
  refine ⟨fun n ↦ f n + n, hf.add (Asymptotics.isBigO_refl ..), ?_⟩
  intro V _ _ G
  obtain ⟨B, _, hB, hev⟩ := exists_even_deletion G
  obtain ⟨D, hg, hd, hcost⟩ := @h V _ _ (G.deleteEdges B) (by
    intro v
    convert! hev v using 2)
  obtain ⟨E, hg', hd', hcard⟩ := extend_decomposition G B D hg hd
  refine ⟨E, hg', hd', ?_⟩
  calc
    (E.card : ℝ) ≤ D.card + B.card := by exact_mod_cast hcard
    _ ≤ f (Fintype.card V) + Fintype.card V := add_le_add hcost (by exact_mod_cast hB)

end Erdos184Aux
