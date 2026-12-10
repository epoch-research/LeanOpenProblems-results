import Submission.OwnerCycle
import Submission.Retirement

/-!
# Paying for owner cycles until few colors remain

At each step, take one representative of each active color so that client sets are
disjoint. An owner cycle removes whole augmented paths. Paths of the same color
need not have disjoint clients, but the edge blocks of *all* paths must be disjoint
so that cycles from different steps can be paid for together.
-/

namespace EGApprox
open SimpleGraph Finset Erdos184

variable {V ι κ : Type*} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
private theorem cycle_cost_one {v : V} {w : G.Walk v v} (hw : w.IsCycle) :
    CostLE w.toSubgraph.spanningCoe 1 := by
  -- Keep only the visited vertices in the one good piece, not the ambient isolates.
  let H : w.toSubgraph.spanningCoe.Subgraph := { w.toSubgraph with adj_sub := fun h ↦ h }
  refine ⟨{H}, ?_, ?_, by simp⟩
  · intro K hK
    obtain rfl := mem_singleton.mp hK
    change Good w.toSubgraph.coe
    refine Or.inl ⟨w.toSubgraph_connected, ?_⟩
    intro x
    rw [Subgraph.coe_degree, Subgraph.degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hw.ncard_neighborSet_toSubgraph_eq_two (w.mem_verts_toSubgraph.mp x.prop)
  · exact ⟨by simp, by simpa using (show H.edgeSet = w.toSubgraph.spanningCoe.edgeSet from rfl)⟩

open scoped Classical in
/-- The unpaid indices represent at most `Z.card` colors, and the paid graph consists
exactly of the other indices' augmented edges (including both spokes of each path).
Each cycle is charged to at least one index removed from the active set. -/
theorem owner_iterate [DecidableEq V] [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (Z : Finset V) (p : ι → OwnerPath G) (c : ι → κ)
    (ho : ∀ i ∈ I, (p i).OwnedBy Z)
    (hcli : ∀ i ∈ I, ∀ j ∈ I, c i ≠ c j → Disjoint (p i).clients (p j).clients)
    (he : (I : Set ι).PairwiseDisjoint (fun i ↦ (p i).edges)) :
    ∃ R ⊆ I, (R.image c).card ≤ Z.card ∧ ∃ P : SimpleGraph V, P ≤ G ∧
      CostLE P (I.card - R.card) ∧ P.edgeFinset = (I \ R).biUnion (fun i ↦ (p i).edges) := by
  induction I using Finset.strongInductionOn with | _ I ih
  by_cases hstop : (I.image c).card ≤ Z.card
  · exact ⟨I, Subset.rfl, hstop, ⊥, bot_le, by simpa using (CostLE.bot (V := V)), by simp⟩
  -- Representatives inherit client disjointness because the color map is injective on them.
  obtain ⟨S, hSI, hinj, himage⟩ := exists_subset_injOn_image_eq_of_surjOn
    (f := c) (I : Set ι) (I.image c) (by rw [coe_image]; exact Set.surjOn_image ..)
  have hlarge : Z.card < S.card := by
    rw [← card_image_of_injOn hinj, himage]
    exact lt_of_not_ge hstop
  have hclients : (S : Set ι).Pairwise (fun i j ↦ Disjoint (p i).clients (p j).clients) :=
    fun i hi j hj hne ↦ hcli i (hSI hi) j (hSI hj) (fun h ↦ hne (hinj hi hj h))
  obtain ⟨J, hJS, hJ, v, w, hw, hwEdges⟩ := exists_ownerCycle_of_lt S Z p
    (fun i hi ↦ ho i (hSI hi)) hclients hlarge
  have hJI : J ⊆ I := fun _ hj ↦ hSI (hJS hj)
  have hlt : I \ J ⊂ I := sdiff_ssubset hJI hJ
  have hsub : I \ J ⊆ I := sdiff_subset
  obtain ⟨R, hR, hcolors, P, hPG, hP, hPe⟩ := ih (I \ J) hlt
    (fun i hi ↦ ho i (hsub hi)) (fun i hi j hj ↦ hcli i (hsub hi) j (hsub hj)) (he.subset hsub)
  let C := w.toSubgraph.spanningCoe
  have hCe : C.edgeFinset = J.biUnion (fun i ↦ (p i).edges) := by
    rw [← hwEdges]
    ext e
    simp only [C, mem_edgeFinset, Subgraph.edgeSet_spanningCoe, Walk.mem_edges_toSubgraph,
      List.mem_toFinset]
  -- Every block paid for recursively lies outside J, even when its color recurs.
  have hdis : Disjoint C P := by
    apply disjoint_edgeFinset.mp
    rw [hCe, hPe, disjoint_biUnion_left]
    intro i hi
    rw [disjoint_biUnion_right]
    intro j hj
    have hj' := mem_sdiff.mp (mem_sdiff.mp hj).1
    exact he (hJI hi) hj'.1 (by rintro rfl; exact hj'.2 hi)
  refine ⟨R, hR.trans hsub, hcolors, C ⊔ P, sup_le w.toSubgraph.spanningCoe_le hPG, ?_, ?_⟩
  · apply ((cycle_cost_one hw).sup hP hdis).mono
    have := card_lt_card hlt
    have := card_le_card hR
    omega
  · have hJIR : J ⊆ I \ R := fun _ hi ↦ mem_sdiff.mpr
        ⟨hJI hi, fun h ↦ (mem_sdiff.mp (hR h)).2 hi⟩
    rw [← Finset.coe_inj, coe_edgeFinset, edgeSet_sup, ← C.coe_edgeFinset, ← P.coe_edgeFinset,
      hCe, hPe, ← Finset.coe_union, ← union_biUnion, sdiff_sdiff_comm, union_sdiff_of_subset hJIR]

end EGApprox
