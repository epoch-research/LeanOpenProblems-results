import Submission.Posa
import Submission.EligibleCore
import Submission.Bipartite
import Submission.PotentialGlue
import Submission.LocalPeel
import Submission.CostMap
import Submission.DenseNumbers

/-! # From semidense retirement to a linear decomposition cost -/

namespace Erdos184Aux

open SimpleGraph Finset
universe u

open scoped Classical in
/-- A retirement on every sufficiently large semidense graph suffices for a uniform
linear bound on the decomposition cost of *all* finite graphs. -/
theorem linear_cost_of_dense13
    (hdense : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V),
      denseThreshold ≤ Fintype.card V →
      (∀ v, (Fintype.card V : ℝ) ^ ((99 : ℝ) / 100) ≤ (G.degree v : ℝ)) →
      Fintype.card V ≤ 10 * A.card →
      ∃ (X : Finset V) (J : SimpleGraph V), X ⊆ A ∧ Fintype.card V ≤ 128 * X.card ∧
        J ≤ G ∧ (∀ v ∈ X, ∀ w ∈ X, G.Adj v w → J.Adj v w) ∧ cost J ≤ 8 * Fintype.card V) :
    ∃ L : ℝ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (cost G : ℝ) ≤ L * Fintype.card V := by
  let U := 4 * denseThreshold + 3
  let K := max (U * 3) 5120
  refine linear_of_retire (@cost) (p := ((99 : ℝ) / 100)⁻¹) (κ := 1 / 10000000)
    (by norm_num) (by norm_num) K ?_ ?_ ?_ ?_
  · intro V _ _ G
    rw [Subsingleton.elim G ⊥, cost_bot]
  · intro V _ G v P hP
    have hs := cost_split P.toSubgraph.spanningCoe_le
    have hc := cost_cycle_le_one hP
    omega
  · exact @Erdos184Prep.posa_block
  · intro V _ dec _ G S B hS hSB hsize hN hmass
    have hdec : dec = Classical.decEq V := Subsingleton.elim _ _
    subst dec
    by_cases hsmall : B.card ≤ U
    · -- The single-edge bound costs at most |B|² ≤ 3 U |S|.
      obtain ⟨H, hH, hc⟩ := local_peel_small (@cost) (@cost_split) (@cost_map_eq)
        (@cost_le_card_edges) G S B hSB hN
      have hsq : B.card ^ 2 ≤ (U * 3) * S.card := by
        simpa only [pow_two, Nat.mul_assoc] using Nat.mul_le_mul hsmall hsize
      have hpay := hsq.trans (Nat.mul_le_mul_right S.card (show U * 3 ≤ K from le_max_left ..))
      exact ⟨S, H, hS, hH, hc.trans (Nat.add_le_add_left hpay _)⟩
    · -- In a larger block, S is not a singleton, so its weight is small.
      have hw := hmass.resolve_left (by
        intro h1
        apply hsmall
        dsimp only [U]
        omega)
      obtain ⟨Q, hQB, hE, hdeg⟩ := Erdos184Prep.core_of_low_weight G
        (α := (99 : ℝ) / 100) (by norm_num) hS hSB hsize hN hw
      have hQn : denseThreshold ≤ Q.card := by
        have hi : (S ∩ Q).card ≤ Q.card := card_le_card inter_subset_right
        dsimp only [U] at hsmall
        omega
      have hn : Fintype.card (Q : Set V) = Q.card := Fintype.card_coe Q
      -- Apply the semidense hypothesis on Q, with the eligible set chosen by LocalPeel.
      obtain ⟨X, _, hBX, H, hH, hc⟩ := local_peel_from_dense (@cost) (@cost_split)
        (@cost_map_eq) G S Q B hSB hQB hE hN 128 8 2 (by
          intro A hA
          obtain ⟨X, J, hXA, hnX, hJ, hcov, hcJ⟩ := hdense (G.induce (Q : Set V)) A
            (by rwa [hn]) (by
                intro v
                rw [hn]
                convert! hdeg v using 2) (by rwa [hn])
          exact ⟨X, hXA, by simpa only [hn] using hnX, J, hJ,
            fun hv hw ha ↦ hcov _ hv _ hw ha, by simpa only [hn] using hcJ⟩) (by
          intro T col hcol
          simpa using cost_bipartite T col hcol)
      have hBpos := card_pos.mpr (hS.mono hSB)
      have hX : X.Nonempty := card_pos.mp (by omega)
      -- |B| ≤ 512|X|, and the dense and bipartite pieces cost at most 10|B|.
      have hpay : (8 + 2) * B.card ≤ K * X.card :=
        (show (8 + 2) * B.card ≤ 5120 * X.card by omega).trans
          (Nat.mul_le_mul_right X.card (show 5120 ≤ K from le_max_right ..))
      exact ⟨X, H, hX, hH, hc.trans (Nat.add_le_add_left hpay _)⟩

end Erdos184Aux
