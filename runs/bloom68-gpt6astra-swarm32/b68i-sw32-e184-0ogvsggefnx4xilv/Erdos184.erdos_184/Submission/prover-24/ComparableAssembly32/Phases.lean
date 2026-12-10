import Submission.ComparableAssembly32.Budget
import Submission.OwnedPhaseAssembly

/-!
# Sequential comparable phases with actual owned-bank and graph ledgers

A finite family of source graphs is absorbed one phase at a time, using one
permanent sampled bank. This module discharges the global prefix quotas, terminal
pool cost sums, support and edge ledgers. The local length-three absorber is the
separate input of `assemble_of_local`; the final root will supply that theorem.
-/

set_option linter.style.openClassical false
set_option autoImplicit false
open scoped BigOperators Classical
noncomputable section

namespace ComparableAssembly32

open OwnedSpokeScales OwnedDegreeBins GlobalDecomposition26

/-- Enumerate the distinct selected phase indices, including the empty family. -/
def phaseIndex (J : Finset ℕ) (i : Fin J.card) : ℕ := (J.orderIsoOfFin rfl i).val

theorem phaseIndex_mem (J : Finset ℕ) (i : Fin J.card) : phaseIndex J i ∈ J :=
  (J.orderIsoOfFin rfl i).property

theorem phaseIndex_injective (J : Finset ℕ) : Function.Injective (phaseIndex J) :=
  Subtype.val_injective.comp (J.orderIsoOfFin rfl).injective

theorem phaseIndex_surjective (J : Finset ℕ) {j : ℕ} (hj : j ∈ J) :
    ∃ i : Fin J.card, phaseIndex J i = j := by
  obtain ⟨i, hi⟩ := (J.orderIsoOfFin rfl).surjective ⟨j, hj⟩
  exact ⟨i, congrArg Subtype.val hi⟩

theorem sum_phaseIndex {M : Type*} [AddCommMonoid M] (J : Finset ℕ) (f : ℕ → M) :
    (∑ i : Fin J.card, f (phaseIndex J i)) = ∑ j ∈ J, f j := by
  exact (Equiv.sum_comp (J.orderIsoOfFin rfl).toEquiv (fun j : J => f j)).trans
    (Finset.sum_coe_sort J f)

theorem biUnion_phaseIndex {W : Type*} [DecidableEq W] (J : Finset ℕ)
    (f : ℕ → Finset W) : Finset.univ.biUnion (fun i : Fin J.card => f (phaseIndex J i)) =
      J.biUnion f := by
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨phaseIndex J i, phaseIndex_mem J i, hi⟩
  · rintro ⟨j, hj, hw⟩
    obtain ⟨i, rfl⟩ := phaseIndex_surjective J hj
    exact ⟨i, hw⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {q : ℕ} {O : OwnedOrientation23.Ownership G}

/-- Actual source-graph assumptions supplied by comparable CFS preprocessing.
No decomposition, run, or scheduling property is a field. -/
structure Family (R : OwnedReservoir.Reservoir q O) (J : Finset ℕ)
    (F : ℕ → SimpleGraph V) : Prop where
  positive : ∀ j ∈ J, 0 < j
  le_original : ∀ j ∈ J, F j ≤ G
  pairwise : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (F i) (F j)
  outside_banks : ∀ j ∈ J, Disjoint (F j).edgeFinset (banks R)
  support_window : ∀ j ∈ J,
    (F j).support ⊆ (OwnedDegreeBins.window (fun v => G.degree v) j : Set V)
  nonbad : ∀ j ∈ J, ∀ v ∈ (F j).support, v ∉ OwnedReservoir.badVertices O R.pool
  degree_le : ∀ j ∈ J, ∀ v, (F j).degree v ≤ 2 * threshold j ^ 2
  edges_le : ∀ j ∈ J, (F j).edgeFinset.card ≤
    (OwnedDegreeBins.window (fun v => G.degree v) j).card * threshold j

/-- The exact native output consumed by the far driver and final physical ledger. -/
structure Absorption (R : OwnedReservoir.Reservoir q O) (J : Finset ℕ)
    (F : ℕ → SimpleGraph V) where
  spent : Finset (Sym2 V)
  pieces : Finset G.Subgraph
  spent_subset : spent ⊆ banks R
  owner_use : ∀ v, (spent ∩ bank R v).card ≤ ∑ j ∈ J, (F j).degree v
  owner_budget : ∀ v, (spent ∩ bank R v).card ≤ 12 * threshold (rank (G.degree v)) ^ 2
  good : ∀ H ∈ pieces, Good H.coe
  pairwise : Set.PairwiseDisjoint (pieces : Set G.Subgraph) SimpleGraph.Subgraph.edgeSet
  footprint_eq : footprint pieces = J.biUnion (fun j => (F j).edgeFinset) ∪ spent
  card_le : (pieces.card : ℝ) ≤ 582 * (Fintype.card V : ℝ)

namespace Family

variable {R : OwnedReservoir.Reservoir q O} {J : Finset ℕ} {F : ℕ → SimpleGraph V}
variable (A : Family R J F)
include A

theorem prefix_degree_budget (i : Fin J.card) (v : V) :
    (∑ k ∈ Finset.Iio i, (F (phaseIndex J k)).degree v) ≤
      12 * threshold (rank (G.degree v)) ^ 2 := by
  calc
    (∑ k ∈ Finset.Iio i, (F (phaseIndex J k)).degree v) ≤
        ∑ k : Fin J.card, (F (phaseIndex J k)).degree v :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ j ∈ J, (F j).degree v := sum_phaseIndex J (fun j => (F j).degree v)
    _ ≤ _ := sum_source_degrees_le J F A.degree_le A.support_window v

theorem prefix_supply (i : Fin J.card) (prior : Finset (Sym2 V))
    (hprior : ∀ v, (prior ∩ bank R v).card ≤
      ∑ k ∈ Finset.Iio i, (F (phaseIndex J k)).degree v)
    {v : V} (hv : 0 < (F (phaseIndex J i)).degree v) :
    64 * (2 * threshold (phaseIndex J i) ^ 2) + (prior ∩ bank R v).card +
      (F (phaseIndex J i)).degree v + 2 ≤ (neighbors R v).card := by
  have hs : v ∈ (F (phaseIndex J i)).support :=
    ((F (phaseIndex J i)).degree_pos_iff_mem_support v).mp hv
  apply local_supply R (F (phaseIndex J i)) prior
    (A.positive _ (phaseIndex_mem J i))
    (A.support_window _ (phaseIndex_mem J i) hs)
    (A.nonbad _ (phaseIndex_mem J i) v hs)
    (A.degree_le _ (phaseIndex_mem J i) v)
  exact (hprior v).trans (A.prefix_degree_budget i v)

/-- Global phase assembly specialized to the actual original-degree banks and windows.
The sole callback is a local bounded-degree absorption at the currently used mask. -/
theorem assemble_of_local
    (step : ∀ (i : Fin J.card) (prior : Finset (Sym2 V)), prior ⊆ banks R →
      (∀ v, (prior ∩ bank R v).card ≤
        ∑ k ∈ Finset.Iio i, (F (phaseIndex J k)).degree v) →
      ∃ (S : Finset (Sym2 V)) (D : Finset G.Subgraph),
        S ⊆ banks R ∧ Disjoint S prior ∧
        (∀ v, (S ∩ bank R v).card ≤ (F (phaseIndex J i)).degree v) ∧
        (∀ H ∈ D, Good H.coe) ∧
        Set.PairwiseDisjoint (D : Set G.Subgraph) SimpleGraph.Subgraph.edgeSet ∧
        footprint D = (F (phaseIndex J i)).edgeFinset ∪ S ∧
        (D.card : ℝ) ≤ ((F (phaseIndex J i)).edgeFinset.card : ℝ) /
          (2 * (threshold (phaseIndex J i) : ℝ) ^ 2) +
          12 * ((terminals R (phaseIndex J i)).card : ℝ) *
            (2 * (threshold (phaseIndex J i) : ℝ) ^ 2)) :
    Nonempty (Absorption R J F) := by
  let src : Fin J.card → Finset (Sym2 V) := fun i => (F (phaseIndex J i)).edgeFinset
  let quota : Fin J.card → V → ℕ := fun i v => (F (phaseIndex J i)).degree v
  let cost : Fin J.card → ℝ := fun i =>
    ((F (phaseIndex J i)).edgeFinset.card : ℝ) / (2 * (threshold (phaseIndex J i) : ℝ) ^ 2) +
      12 * ((terminals R (phaseIndex J i)).card : ℝ) * (2 * (threshold (phaseIndex J i) : ℝ) ^ 2)
  have hdisj : Pairwise (fun i j => Disjoint (src i) (src j)) := by
    intro i j hij
    exact SimpleGraph.disjoint_edgeFinset.mpr (A.pairwise _ (phaseIndex_mem J i) _
      (phaseIndex_mem J j) ((phaseIndex_injective J).ne hij))
  obtain ⟨S, D, hS, _, hquota, _, hgood, hlocal, hfoot, hcost, _⟩ :=
    OwnedPhaseAssembly.exists_absorb_phases (G := G) ∅ (banks R) (bank R) src quota cost
      (Finset.empty_subset _) hdisj (fun i => A.outside_banks _ (phaseIndex_mem J i)) (by
        intro i U _ hUB hUquota
        have hU' : ∀ v, (U ∩ bank R v).card ≤
            ∑ k ∈ Finset.Iio i, (F (phaseIndex J k)).degree v := by
          intro v
          have hv := hUquota v
          simp only [Finset.empty_inter, Finset.card_empty, zero_add] at hv
          convert! hv using 1
          congr 1
          ext e
          simp only [Finset.mem_inter]
        obtain ⟨Si, Di, hSi, hSU, huse, hgood, hpair, hfoot, hcount⟩ := step i U hUB hU'
        refine ⟨Si, Di, hSi, hSU, ?_, hgood, hpair, ?_, hcount⟩
        · intro v
          convert! huse v using 1
          congr 1
          ext e
          simp only [Finset.mem_inter]
        · convert! hfoot using 1
          ext e
          simp only [Finset.mem_union, src])
  have hquota' : ∀ v, (S ∩ bank R v).card ≤ ∑ j ∈ J, (F j).degree v := by
    intro v
    have hq := hquota v
    rw [show (∑ i : Fin J.card, quota i v) = ∑ j ∈ J, (F j).degree v from
      sum_phaseIndex J (fun j => (F j).degree v)] at hq
    convert! hq using 1
    congr 1
    ext e
    simp only [Finset.mem_inter]
  have hfoot' : footprint D = J.biUnion (fun j => (F j).edgeFinset) ∪ S := by
    have hf : Finset.univ.biUnion src = J.biUnion (fun j => (F j).edgeFinset) := by
      convert! biUnion_phaseIndex J (fun j => (F j).edgeFinset) using 1
    convert! hfoot using 1
    ext e
    have he := congrArg (fun S : Finset (Sym2 V) => e ∈ S) hf
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    simpa only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] using
      Iff.of_eq (congrArg (fun P : Prop => P ∨ e ∈ S) he.symm)
  have hcost' : (D.card : ℝ) ≤ 582 * (Fintype.card V : ℝ) := by
    apply hcost.trans
    have heq : (∑ i : Fin J.card, cost i) = ∑ j ∈ J,
        (((F j).edgeFinset.card : ℝ) / (2 * (threshold j : ℝ) ^ 2) +
          12 * ((terminals R j).card : ℝ) * (2 * (threshold j : ℝ) ^ 2)) := by
      exact sum_phaseIndex J (fun j => ((F j).edgeFinset.card : ℝ) /
        (2 * (threshold j : ℝ) ^ 2) +
        12 * ((terminals R j).card : ℝ) * (2 * (threshold j : ℝ) ^ 2))
    rw [heq]
    exact total_absorption_cost_le R J F A.edges_le
  refine ⟨⟨S, D, hS, hquota', ?_, hgood, hlocal, hfoot', hcost'⟩⟩
  intro v
  exact (hquota' v).trans (sum_source_degrees_le J F A.degree_le A.support_window v)

end Family

end ComparableAssembly32
