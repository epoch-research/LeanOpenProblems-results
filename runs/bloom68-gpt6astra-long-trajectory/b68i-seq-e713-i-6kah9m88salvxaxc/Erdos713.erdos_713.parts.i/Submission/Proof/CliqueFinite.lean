import Submission.Proof.CliqueRemoval
import Mathlib.Data.Set.Card

/-! # Instance-free finite APIs and the far-from-clique-free formulation -/
set_option maxHeartbeats 0

open Finset Fintype
namespace SimpleGraph

universe u

/-- The instance-free cardinality of the actual set of cliques agrees with
Mathlib's finite clique count. -/
lemma nat_card_cliqueSet {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    Nat.card (G.cliqueSet n) = #(G.cliqueFinset n) := by
  rw [← coe_cliqueFinset]
  simp only [Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Explicit non-strict removal for any finite vertex type. No decidability or
chosen enumeration of the graph is part of the public hypotheses. -/
theorem clique_removal_finite {V : Type u} [Finite V] (G : SimpleGraph V)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hG : (Nat.card (G.cliqueSet n) : ℝ) ≤
      (cliqueRemovalBound n ε / 2) * (Nat.card V : ℝ) ^ n) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.CliqueFree n ∧
      (Nat.card ↥(G.edgeSet \ H.edgeSet) : ℝ) ≤ ε * (Nat.card V : ℝ) ^ 2 := by
  classical
  let := Fintype.ofFinite V
  have hc : (#(G.cliqueFinset n) : ℝ) ≤
      (cliqueRemovalBound n ε / 2) * (card V : ℝ) ^ n := by
    rw [nat_card_cliqueSet G n, Nat.card_eq_fintype_card] at hG
    exact hG
  obtain ⟨D, hD, hfree, hcost⟩ := G.clique_removal_le hn hε hc
  let H := G.deleteEdges D
  refine ⟨H, G.deleteEdges_le D, hfree, ?_⟩
  have heq : Nat.card ↥(G.edgeSet \ H.edgeSet) = #D := by
    rw [← coe_edgeFinset G, ← coe_edgeFinset H, ← coe_sdiff]
    simp only [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    change #(G.edgeFinset \ (G.deleteEdges D).edgeFinset) = #D
    rw [edgeFinset_deleteEdges, Finset.sdiff_sdiff_eq_self hD]
  rw [heq, Nat.card_eq_fintype_card]
  exact hcost

/-- **General finite clique removal, fully quantified.** The same positive
`δ` works for every finite vertex type and every simple graph. `H` is spanning:
it is a graph on the original `V`, and its actual deleted edge set satisfies
the quadratic budget. All finite orders, including the empty type, are covered. -/
theorem finite_clique_removal (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (Nat.card (G.cliqueSet n) : ℝ) < δ * (Nat.card V : ℝ) ^ n →
      ∃ H : SimpleGraph V, H ≤ G ∧ H.CliqueFree n ∧
        (Nat.card ↥(G.edgeSet \ H.edgeSet) : ℝ) ≤ ε * (Nat.card V : ℝ) ^ 2 := by
  refine ⟨cliqueRemovalBound n ε / 2, half_pos (cliqueRemovalBound_pos n hε), ?_⟩
  intro V _ G hG
  exact G.clique_removal_finite hn hε hG.le

/-- A stronger quantified form with a non-strict clique-count premise. In
particular its premise is genuinely satisfiable on the empty vertex type. -/
theorem finite_clique_removal_le (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (Nat.card (G.cliqueSet n) : ℝ) ≤ δ * (Nat.card V : ℝ) ^ n →
      ∃ H : SimpleGraph V, H ≤ G ∧ H.CliqueFree n ∧
        (Nat.card ↥(G.edgeSet \ H.edgeSet) : ℝ) ≤ ε * (Nat.card V : ℝ) ^ 2 := by
  exact ⟨cliqueRemovalBound n ε / 2, half_pos (cliqueRemovalBound_pos n hε),
    fun _ _ G hG => G.clique_removal_finite hn hε hG⟩

/-- Literal finite deletion-set version of the fully finite API. -/
theorem clique_removal_finite_deleteEdges {V : Type u} [Finite V] (G : SimpleGraph V)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hG : (Nat.card (G.cliqueSet n) : ℝ) ≤
      (cliqueRemovalBound n ε / 2) * (Nat.card V : ℝ) ^ n) :
    ∃ D : Finset (Sym2 V), (D : Set (Sym2 V)) ⊆ G.edgeSet ∧
      (G.deleteEdges D).CliqueFree n ∧ (#D : ℝ) ≤ ε * (Nat.card V : ℝ) ^ 2 := by
  classical
  let := Fintype.ofFinite V
  have hc : (#(G.cliqueFinset n) : ℝ) ≤
      (cliqueRemovalBound n ε / 2) * (card V : ℝ) ^ n := by
    rw [nat_card_cliqueSet G n, Nat.card_eq_fintype_card] at hG
    exact hG
  obtain ⟨D, hD, hfree, hcost⟩ := G.clique_removal_le hn hε hc
  refine ⟨D, ?_, hfree, ?_⟩
  · simpa only [← coe_edgeFinset G, coe_subset] using hD
  · simpa only [Nat.card_eq_fintype_card] using hcost

/-- Far from `K_n`-free implies positive clique density. This is derived from
the actual deletion-set theorem, not used as an unproved removal assumption. -/
theorem DeleteFar.le_card_cliqueFinset {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε)
    (hfar : G.DeleteFar (fun H => H.CliqueFree n) (ε * (card V : ℝ) ^ 2)) :
    cliqueRemovalBound n (ε / 2) * (card V : ℝ) ^ n ≤ #(G.cliqueFinset n) := by
  classical
  cases isEmpty_or_nonempty V
  · simp [Fintype.card_eq_zero, show n ≠ 0 by omega]
  · by_contra! h
    obtain ⟨D, hD, hfree, hcost⟩ := G.clique_removal_deleteEdges (half_pos hε) h
    have hlower := hfar hD hfree
    have hN : 0 < (card V : ℝ) ^ 2 := by positivity
    nlinarith

end SimpleGraph
