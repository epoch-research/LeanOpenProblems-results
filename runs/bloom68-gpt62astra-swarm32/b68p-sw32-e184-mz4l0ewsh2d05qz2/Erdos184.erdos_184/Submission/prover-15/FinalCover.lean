import Submission.FinalDense
import Submission.Posa
import Submission.EligibleCore
import Submission.PotentialGlue
import Submission.LocalPeel
import Submission.CostMap
import Submission.Bipartite

/-! # Global assembly of the cycle-and-edge decomposition bound -/

namespace Erdos184Aux
open SimpleGraph Finset
open scoped Classical
universe u

private def localConstant (M : ℕ) : ℕ := 3*(4*M + 3) + 8*512

private theorem retire_cost :
    RetireProperty.{u} @cost ((99/100 : ℝ)⁻¹) (1 / 10000000) (localConstant denseThreshold) := by
  intro V _ dec _ G S B hS hSB hsize hN hw
  classical
  have hdec : dec = Classical.decEq V := Subsingleton.elim _ _
  subst dec
  by_cases hsmall : B.card ≤ 4 * denseThreshold + 3
  · obtain ⟨H,hH,hc⟩ := local_peel_small @cost @cost_split @cost_map_eq @cost_le_card_edges G S B hSB hN
    refine ⟨S,H,hS,hH,hc.trans (Nat.add_le_add_left ?_ _)⟩
    calc B.card^2 = B.card * B.card := sq _
         _ ≤ (4*denseThreshold+3) * (3 * S.card) := Nat.mul_le_mul hsmall hsize
         _ = (3*(4*denseThreshold+3))*S.card := by ring
         _ ≤ _ := Nat.mul_le_mul_right S.card (Nat.le_add_right _ _)
  · obtain hweight | hweight := hw
    · omega
    obtain ⟨Q,hQB,hlarge,hd⟩ := Erdos184Prep.core_of_low_weight G (α := (99/100 : ℝ))
      (by norm_num) hS hSB hsize hN hweight
    have hIQ : (S ∩ Q).card ≤ Q.card := Finset.card_le_card Finset.inter_subset_right
    have ht : denseThreshold ≤ Q.card := by omega
    have cQ : Fintype.card (Q : Set V) = Q.card := by simp
    have dense (A : Finset (Q : Set V)) (hA : Q.card ≤ 10 * A.card) :
        ∃ X ⊆ A, Q.card ≤ 128 * X.card ∧
          ∃ J : SimpleGraph (Q : Set V), J ≤ G.induce (Q : Set V) ∧
            (∀ {v w}, v ∈ X → w ∈ X → (G.induce (Q : Set V)).Adj v w → J.Adj v w) ∧
            cost J ≤ 6 * Q.card := by
      obtain ⟨X,J,hX,hc,hJ,hT,hcost⟩ := dense_cover (G.induce (Q : Set V)) A (cQ ▸ ht)
        (fun v ↦ by rw [cQ]; convert! hd v using 3) (cQ ▸ hA)
      exact ⟨X,hX,cQ ▸ hc,J,hJ,fun hv hw ↦ hT _ hv _ hw,cQ ▸ hcost⟩
    obtain ⟨X,_hXS,hsizeX,H,hH,hpay⟩ := local_peel_from_dense @cost @cost_split @cost_map_eq
      G S Q B hSB hQB hlarge hN 128 6 2 dense (fun T c h ↦ by simpa using cost_bipartite T c h)
    have hpos := (hS.mono hSB).card_pos
    refine ⟨X,H,Finset.card_pos.mp (by omega),hH,hpay.trans (Nat.add_le_add_left ?_ _)⟩
    calc (6+2)*B.card ≤ 8*(512*X.card) := Nat.mul_le_mul_left _ hsizeX
         _ = (8*512)*X.card := Nat.mul_assoc .. |>.symm
         _ ≤ _ := Nat.mul_le_mul_right X.card (Nat.le_add_left _ _)

/-- A real absolute constant bounds the minimum size of a decomposition by the
order of the graph, uniformly over all graphs on finite vertex types. -/
theorem linear_cost : ∃ L : ℝ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (cost G : ℝ) ≤ L * Fintype.card V := by
  apply linear_of_retire @cost (p := (99/100 : ℝ)⁻¹) (κ := (1 / 10000000)) (by norm_num) (by norm_num)
    (localConstant denseThreshold) _ _ @Erdos184Prep.posa_block retire_cost
  · intro V _ _ G
    rw [show G = ⊥ from Subsingleton.elim _ _]
    exact cost_bot
  · intro V _ G v P hP
    have h1 := cost_split P.toSubgraph.spanningCoe_le
    have h2 := cost_cycle_le_one hP
    omega

end Erdos184Aux
