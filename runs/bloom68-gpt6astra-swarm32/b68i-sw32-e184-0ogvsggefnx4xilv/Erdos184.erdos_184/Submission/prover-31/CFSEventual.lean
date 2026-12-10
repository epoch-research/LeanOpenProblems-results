import Submission.CFSPacking

/-!
# Finite-cutoff extension of order approximations

This file constructs an actual singleton-edge packing and uses it to extend a
uniform large-order approximation to every finite graph. It does not assert the
large-order approximation: that remains an explicit input.
-/

open scoped Classical

namespace CFSApproximation

open SimpleGraph

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Every finite graph is exactly packed into individual edges. In particular,
this covers empty vertex types without a nonempty-graph assumption. -/
theorem exists_singleton_packing (G : SimpleGraph V) :
    ∃ P : Packing G,
      P.residual = ⊥ ∧ P.pieces.card ≤ G.edgeFinset.card ∧
      (∀ H ∈ P.pieces, H.coe.edgeFinset.card = 1) := by
  suffices ∀ m : ℕ, ∀ G : SimpleGraph V, G.edgeFinset.card = m →
      ∃ P : Packing G,
        P.residual = ⊥ ∧ P.pieces.card ≤ G.edgeFinset.card ∧
        (∀ H ∈ P.pieces, H.coe.edgeFinset.card = 1) from this _ G rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G hm
    by_cases hG : G = ⊥
    · exact ⟨Packing.refl G, hG, by simp, by simp⟩
    · obtain ⟨v, w, hvw⟩ := ne_bot_iff_exists_adj.mp hG
      have hcard : (G.subgraphOfAdj hvw).coe.edgeFinset.card = 1 := by
        rw [coe_edgeFinset_card, edgeSet_subgraphOfAdj, Set.ncard_singleton]
      have hgood : Good (G.subgraphOfAdj hvw).coe := by
        right
        simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using hcard
      let S := Packing.single (G.subgraphOfAdj hvw) hgood
      have hcount : S.residual.edgeFinset.card + 1 = G.edgeFinset.card := by
        simpa only [coe_edgeFinset_card, edgeSet_subgraphOfAdj, Set.ncard_singleton]
          using Packing.single_edge_count (G.subgraphOfAdj hvw) hgood
      have hlt : S.residual.edgeFinset.card < m := by omega
      obtain ⟨Q, hQbot, hQc, hQedges⟩ := ih _ hlt S.residual rfl
      refine ⟨S.comp Q, hQbot, ?_, ?_⟩
      · have hc := S.comp_card_le Q
        have hSc : S.pieces.card = 1 := Packing.single_card _ _
        rw [hSc] at hc
        simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hcount hQc ⊢
        omega
      · intro H hH
        rcases Finset.mem_union.mp hH with hH | hH
        · have hHeq : H = G.subgraphOfAdj hvw := Finset.mem_singleton.mp hH
          subst H
          rw [coe_edgeFinset_card, edgeSet_subgraphOfAdj, Set.ncard_singleton]
        · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hH
          have hh := hQedges J hJ
          simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hh ⊢
          exact hh

/-- The crude quadratic bound on edge count needed only below the fixed cutoff. -/
lemma edge_count_le_order_sq (G : SimpleGraph V) :
    G.edgeFinset.card ≤ Fintype.card V ^ 2 :=
  (card_edgeFinset_le_card_choose_two (G := G)).trans (Nat.choose_le_pow _ _)

/-- A uniform approximate packing above a fixed order cutoff extends to all
orders. Only the linear paid constant changes; the residual exponent is exact.
There is no restriction on the exponent because a zero residue is nonnegative
below the cutoff. -/
theorem OrderApproximation.of_cutoff {K ε : ℝ} (N : ℕ)
    (hlarge : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      N ≤ Fintype.card W →
      ∃ P : Packing H,
        (P.pieces.card : ℝ) ≤ K * Fintype.card W ∧
        (P.residual.edgeFinset.card : ℝ) ≤ (Fintype.card W : ℝ) ^ (2 - ε)) :
    OrderApproximation.{u} (max K (N : ℝ)) ε := by
  intro W inst H
  by_cases hn : N ≤ Fintype.card W
  · obtain ⟨P, hpaid, hres⟩ := hlarge W H hn
    refine ⟨P, hpaid.trans ?_, hres⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  · obtain ⟨P, hbot, hpaid, _⟩ := exists_singleton_packing H
    refine ⟨P, ?_, ?_⟩
    · have hn' : Fintype.card W ≤ N := by omega
      have he : H.edgeFinset.card ≤ N * Fintype.card W := by
        calc
          H.edgeFinset.card ≤ Fintype.card W ^ 2 := edge_count_le_order_sq H
          _ ≤ N * Fintype.card W := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn'
      calc
        (P.pieces.card : ℝ) ≤ (N : ℝ) * Fintype.card W := by exact_mod_cast hpaid.trans he
        _ ≤ max K (N : ℝ) * Fintype.card W :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
    · simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard, hbot, edgeSet_bot,
        Set.ncard_empty, Nat.cast_zero] using
        Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card W)) (2 - ε)

/-- Existential form of the cutoff bridge, with the nonnegative linear constant
required by the contraction theorems. -/
theorem exists_orderApproximation_of_cutoff {K ε : ℝ} (N : ℕ)
    (hlarge : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      N ≤ Fintype.card W →
      ∃ P : Packing H,
        (P.pieces.card : ℝ) ≤ K * Fintype.card W ∧
        (P.residual.edgeFinset.card : ℝ) ≤ (Fintype.card W : ℝ) ^ (2 - ε)) :
    ∃ K' : ℝ, 0 ≤ K' ∧ OrderApproximation.{u} K' ε :=
  ⟨max K (N : ℝ), (Nat.cast_nonneg N).trans (le_max_right _ _),
    OrderApproximation.of_cutoff N hlarge⟩

end CFSApproximation
