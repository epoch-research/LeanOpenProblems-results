import Submission.PotentialGlue
import Submission.LocalPeel
import Submission.EligibleCore
import Submission.Posa
import Submission.CostMap
import Submission.Bipartite
import Submission.DenseNumbers

/-! # A uniform natural coefficient from dense retirement

The dense callback is applied to the induced semidense core, not the ambient
graph. The complement and heavy-cycle cases are then handled by the degree
potential induction. All the graph types used in the induction live in `Type u`.
-/

namespace Erdos184Aux

universe u

open SimpleGraph Finset

open scoped Classical in
/-- The dense-retirement theorem, with its published `128` and `8` constants,
suffices for a uniform integer linear bound on the cycle-and-edge cost. -/
theorem linear_bound_from_dense4
    (hDense : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (A : Finset V), denseThreshold ≤ Fintype.card V →
      (∀ v, (Fintype.card V : ℝ) ^ ((99 : ℝ) / 100) ≤ (G.degree v : ℝ)) →
      Fintype.card V ≤ 10 * A.card →
      ∃ (X : Finset V) (J : SimpleGraph V), X ⊆ A ∧ Fintype.card V ≤ 128 * X.card ∧
        J ≤ G ∧ (∀ v ∈ X, ∀ w ∈ X, G.Adj v w → J.Adj v w) ∧
        cost J ≤ 8 * Fintype.card V) :
    ∃ K : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      cost G ≤ K * Fintype.card V := by
  classical
  let p : ℝ := ((99 : ℝ) / 100)⁻¹
  let κ : ℝ := 1 / 10000000
  let K₀ : ℕ := max 5120 (12 * denseThreshold)
  have hRet : RetireProperty.{u} @cost p κ K₀ := by
    intro V _ dec _ G S B hS hSB hsize hN hm
    have hdec : dec = Classical.decEq V := Subsingleton.elim _ _
    subst dec
    by_cases hB : B.card ≤ 4 * denseThreshold
    · -- The whole small block can be paid for with single edges.
      obtain ⟨H, hH, hc⟩ := local_peel_small @cost @cost_split @cost_map_eq
        @cost_le_card_edges G S B hSB hN
      refine ⟨S, H, hS, hH, hc.trans (Nat.add_le_add_left ?_ _)⟩
      calc B.card ^ 2 = B.card * B.card := sq B.card
           _ ≤ (4 * denseThreshold) * (3 * S.card) := Nat.mul_le_mul hB hsize
           _ = (12 * denseThreshold) * S.card := by ring
           _ ≤ K₀ * S.card := Nat.mul_le_mul_right _ (le_max_right ..)
    · -- Now S is not a singleton, so we have the low-weight hypothesis.
      have hM : 0 < denseThreshold := by unfold denseThreshold; positivity
      have hmass := hm.resolve_left (by omega)
      obtain ⟨Q, hQB, hE, hdeg⟩ := Erdos184Prep.core_of_low_weight G
        (α := (99 : ℝ) / 100) (by norm_num) hS hSB hsize hN hmass
      have hinter : (S ∩ Q).card ≤ Q.card := card_le_card inter_subset_right
      have hn : denseThreshold ≤ Q.card := by omega
      have hcardQ : Fintype.card (Q : Set V) = Q.card := Fintype.card_coe Q
      obtain ⟨X, _, hBX, H, hH, hc⟩ := local_peel_from_dense @cost @cost_split @cost_map_eq
        G S Q B hSB hQB hE hN 128 8 2 (by
          intro A hA
          obtain ⟨X, J, hXA, hX, hJ, hcov, hc⟩ := hDense (G.induce (Q : Set V)) A
            (by rwa [hcardQ]) (by
              rw [hcardQ]
              intro v
              convert! hdeg v using 2) (by rwa [hcardQ])
          exact ⟨X, hXA, hcardQ ▸ hX, J, hJ, fun hv hw ha ↦ hcov _ hv _ hw ha,
            hcardQ ▸ hc⟩) (by
          intro T col hb
          exact (cost_bipartite T col hb).trans_eq (congrArg (2 * ·) (Fintype.card_coe B)))
      have hpos : 0 < B.card := card_pos.mpr (hS.mono hSB)
      refine ⟨X, H, card_pos.mp (by omega), hH, hc.trans (Nat.add_le_add_left ?_ _)⟩
      calc (8 + 2) * B.card ≤ 5120 * X.card := by omega
           _ ≤ K₀ * X.card := Nat.mul_le_mul_right _ (le_max_left ..)
  obtain ⟨L, hL⟩ := linear_of_retire @cost (p := p) (κ := κ) (by norm_num [p])
    (by norm_num [κ]) K₀ (by
      intro V _ _ G
      rw [Subsingleton.elim G ⊥, cost_bot]) (by
      intro V _ G v P hP
      have hs := cost_split P.toSubgraph.spanningCoe_le
      have hc := cost_cycle_le_one hP
      omega) @Erdos184Prep.posa_block hRet
  refine ⟨⌈L⌉₊, ?_⟩
  intro V _ _ G
  exact_mod_cast (hL G).trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil L) (Nat.cast_nonneg (Fintype.card V)))

end Erdos184Aux
