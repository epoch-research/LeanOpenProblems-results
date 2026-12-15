import Submission.RankTwo.Sharp.Barrier

/-!
# Counting vertices by connected components

For a finite graph, every component of size `n` contributes `n/2` units of
matching budget plus one additional vertex precisely when `n` is odd.
-/

namespace Erdos20SharpRankTwo

open Finset Set
open scoped BigOperators

/-- The sum of all connected-component orders is the order of the graph. -/
theorem sum_component_orders {V : Type} [Fintype V] (Q : SimpleGraph V) [Fintype Q.ConnectedComponent] :
    (∑ c : Q.ConnectedComponent, c.supp.ncard) = Fintype.card V := by
  classical
  have hpair : (↑(Finset.univ : Finset Q.ConnectedComponent) : Set Q.ConnectedComponent).PairwiseDisjoint
      (fun c => c.supp.toFinset) := by
    intro a ha b hb hab
    exact Set.disjoint_toFinset.mpr (SimpleGraph.pairwise_disjoint_supp_connectedComponent Q hab)
  have hunion : (Finset.univ : Finset Q.ConnectedComponent).biUnion
      (fun c => c.supp.toFinset) = (Finset.univ : Finset V) := by
    apply Finset.coe_injective
    simpa only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.coe_toFinset] using Q.iUnion_connectedComponentSupp
  calc
    (∑ c : Q.ConnectedComponent, c.supp.ncard) =
        ∑ c : Q.ConnectedComponent, c.supp.toFinset.card := by
      apply Finset.sum_congr rfl
      intro c hc
      exact Set.ncard_eq_toFinset_card' _
    _ = ((Finset.univ : Finset Q.ConnectedComponent).biUnion
        (fun c => c.supp.toFinset)).card := (Finset.card_biUnion hpair).symm
    _ = Fintype.card V := by rw [hunion, Finset.card_univ]

/-- The odd-component count is the sum of the order remainders modulo two. -/
theorem odd_component_count_eq_mod_sum {V : Type} [Fintype V] (Q : SimpleGraph V) [Fintype Q.ConnectedComponent] :
    Q.oddComponents.ncard = ∑ c : Q.ConnectedComponent, c.supp.ncard % 2 := by
  classical
  let I : Finset Q.ConnectedComponent := Finset.univ.filter (fun c => c.supp.ncard % 2 = 1)
  have hI : (I : Set Q.ConnectedComponent) = Q.oddComponents := by
    ext c
    simp [I, Nat.odd_iff]
  calc
    Q.oddComponents.ncard = I.card := by rw [← hI, Set.ncard_coe_finset]
    _ = ∑ c : Q.ConnectedComponent, if c.supp.ncard % 2 = 1 then 1 else 0 := by
      exact Finset.card_filter _ _
    _ = ∑ c : Q.ConnectedComponent, c.supp.ncard % 2 := by
      apply Finset.sum_congr rfl
      intro c hc
      have hm : c.supp.ncard % 2 < 2 := Nat.mod_lt _ (by decide)
      split_ifs <;> omega

/-- The exact odd-component budget identity. -/
theorem component_budget_identity {V : Type} [Fintype V] (Q : SimpleGraph V) [Fintype Q.ConnectedComponent] :
    2 * (∑ c : Q.ConnectedComponent, c.supp.ncard / 2) + Q.oddComponents.ncard =
      Fintype.card V := by
  classical
  rw [odd_component_count_eq_mod_sum]
  calc
    2 * (∑ c : Q.ConnectedComponent, c.supp.ncard / 2) +
        ∑ c : Q.ConnectedComponent, c.supp.ncard % 2 =
      ∑ c : Q.ConnectedComponent, (2 * (c.supp.ncard / 2) + c.supp.ncard % 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ c : Q.ConnectedComponent, c.supp.ncard := by
      apply Finset.sum_congr rfl
      intro c hc
      omega
    _ = Fintype.card V := sum_component_orders Q

end Erdos20SharpRankTwo
