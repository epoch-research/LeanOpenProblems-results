import Submission.FreshPhaseIteration
import Submission.GlobalDecomposition26

/-!
# Sequential graph phases using one permanent bank of original edges

A local absorber may depend on all previously used spokes. This module iterates
such absorbers in the prescribed finite order, preserves their original-edge
footprints, adds per-owner usage quotas, and flattens their actual graph pieces.
It is independent of how each absorber chooses paths or cycles.
-/

namespace OwnedPhaseAssembly

open SimpleGraph GlobalDecomposition26
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}

open scoped Classical in
/-- Compose local source absorptions while carrying the exact used-spoke mask.
The source families are fixed and pairwise edge-disjoint, and no source edge is a
bank edge. The callback must actually solve each phase at every mask satisfying
its cumulative quota bound; a final schedule or decomposition is not assumed. -/
theorem exists_absorb_phases (initial Banks : Finset (Sym2 V))
    (bank : V → Finset (Sym2 V)) (source : Fin m → Finset (Sym2 V))
    (quota : Fin m → V → ℕ) (cost : Fin m → ℝ)
    (hinit : initial ⊆ Banks)
    (hsource : Pairwise (fun i j => Disjoint (source i) (source j)))
    (hsourceBank : ∀ i, Disjoint (source i) Banks)
    (step : ∀ (i : Fin m) (U : Finset (Sym2 V)),
      initial ⊆ U → U ⊆ Banks →
      (∀ v, (U ∩ bank v).card ≤
        (initial ∩ bank v).card + ∑ j ∈ Finset.Iio i, quota j v) →
      ∃ (S : Finset (Sym2 V)) (D : Finset G.Subgraph),
        S ⊆ Banks ∧ Disjoint S U ∧
        (∀ v, (S ∩ bank v).card ≤ quota i v) ∧
        (∀ H ∈ D, Good H.coe) ∧
        Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet ∧
        footprint D = source i ∪ S ∧ (D.card : ℝ) ≤ cost i) :
    ∃ (S : Finset (Sym2 V)) (D : Finset G.Subgraph),
      S ⊆ Banks ∧ Disjoint S initial ∧
      (∀ v, (S ∩ bank v).card ≤ ∑ i, quota i v) ∧
      (∀ v, ((initial ∪ S) ∩ bank v).card ≤
        (initial ∩ bank v).card + ∑ i, quota i v) ∧
      (∀ H ∈ D, Good H.coe) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet ∧
      footprint D = Finset.univ.biUnion source ∪ S ∧
      (D.card : ℝ) ≤ ∑ i, cost i ∧ Disjoint (footprint D) initial := by
  classical
  let A := Finset (Sym2 V) × Finset G.Subgraph
  let res : A → Finset (Sym2 V) := Prod.fst
  let Valid : Fin m → Finset (Sym2 V) → A → Prop := fun i _ x =>
    (∀ H ∈ x.2, Good H.coe) ∧
    Set.PairwiseDisjoint (x.2 : Set G.Subgraph) Subgraph.edgeSet ∧
    footprint x.2 = source i ∪ x.1 ∧ (x.2.card : ℝ) ≤ cost i
  obtain ⟨f, hf⟩ := FreshPhaseIteration.exists_schedule initial Banks bank quota res Valid (by
    intro i U hUinit hUBanks hUquota
    have hUB : U ⊆ Banks := hUBanks.trans (Finset.union_subset hinit Finset.Subset.rfl)
    obtain ⟨S, D, hS, hSU, hquota, hgood, hlocal, hfoot, hcost⟩ :=
      step i U hUinit hUB hUquota
    exact ⟨(S, D), ⟨hgood, hlocal, hfoot, hcost⟩, hS, hSU, hquota⟩)
  let spent : Fin m → Finset (Sym2 V) := fun i => (f i).1
  let pieces : Fin m → Finset G.Subgraph := fun i => (f i).2
  let S := Finset.univ.biUnion spent
  let D := Finset.univ.biUnion pieces
  have hspent : ∀ i, spent i ⊆ Banks := hf.footprint_subset
  have hfoot : ∀ i, footprint (pieces i) = source i ∪ spent i :=
    fun i => (hf.good i).2.2.1
  have hS : S ⊆ Banks := Finset.biUnion_subset.mpr (fun i _ => hspent i)
  have hSinit : Disjoint S initial := by
    apply (Finset.disjoint_biUnion_left _ _ _).mpr
    intro i _
    exact hf.disjoint_initial i
  have hquota : ∀ v, (S ∩ bank v).card ≤ ∑ i, quota i v := by
    intro v
    apply (FreshPhaseIteration.card_biUnion_inter_le Finset.univ spent (bank v)).trans
    exact Finset.sum_le_sum (fun i _ => hf.phase_usage i v)
  have htotal : ∀ v, ((initial ∪ S) ∩ bank v).card ≤
      (initial ∩ bank v).card + ∑ i, quota i v := hf.total_usage
  have hgood : ∀ H ∈ D, Good H.coe := by
    intro H hH
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hH
    exact (hf.good i).1 H hi
  have hcross : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun i => footprint (pieces i)) := by
    intro i _ j _ hij
    change Disjoint (footprint (pieces i)) (footprint (pieces j))
    rw [hfoot i, hfoot j]
    apply Finset.disjoint_union_left.mpr
    constructor
    · apply Finset.disjoint_union_right.mpr
      exact ⟨hsource hij, (hsourceBank i).mono_right (hspent j)⟩
    · apply Finset.disjoint_union_right.mpr
      exact ⟨((hsourceBank j).mono_right (hspent i)).symm, hf.pairwise_disjoint hij⟩
  have hlocal : Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet :=
    pairwise_biUnion Finset.univ pieces (fun i _ => (hf.good i).2.1) hcross
  have hcover : footprint D = Finset.univ.biUnion source ∪ S := by
    rw [footprint_biUnion]
    calc
      Finset.univ.biUnion (fun i => footprint (pieces i)) =
          Finset.univ.biUnion (fun i => source i ∪ spent i) :=
        Finset.biUnion_congr rfl (fun i _ => hfoot i)
      _ = _ := Finset.biUnion_union
  have hcost : (D.card : ℝ) ≤ ∑ i, cost i := by
    calc
      (D.card : ℝ) ≤ ∑ i, ((pieces i).card : ℝ) := by
        exact_mod_cast biUnion_card_le Finset.univ pieces
      _ ≤ ∑ i, cost i := Finset.sum_le_sum (fun i _ => (hf.good i).2.2.2)
  have hnew : Disjoint (footprint D) initial := by
    rw [hcover]
    apply Finset.disjoint_union_left.mpr
    refine ⟨?_, hSinit⟩
    apply (Finset.disjoint_biUnion_left _ _ _).mpr
    intro i _
    exact (hsourceBank i).mono_right hinit
  exact ⟨S, D, hS, hSinit, hquota, htotal, hgood, hlocal, hcover, hcost, hnew⟩

end OwnedPhaseAssembly
