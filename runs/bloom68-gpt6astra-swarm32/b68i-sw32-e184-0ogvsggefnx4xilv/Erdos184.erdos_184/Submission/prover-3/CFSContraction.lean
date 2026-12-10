import Submission.CFSGreedy
import Submission.CFSPartition

/-!
# CFS average-degree contraction from explicit order approximation

The hypothesis `OrderApproximation K ε` is never asserted here. Given that
hypothesis, DFS localization converts the order power `2-ε` into the degree
power `1-ε`, paying a linear number of genuine cycle/single-edge pieces.
-/

open scoped Classical

set_option maxHeartbeats 800000

namespace CFSApproximation

open SimpleGraph

universe u

variable {V : Type u} [Fintype V] {K ε : ℝ}

lemma rpow_two_sub_le {x M ε : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) (hε : ε ≤ 1) :
    x ^ (2 - ε) ≤ x * M ^ (1 - ε) := by
  have hr : 0 ≤ 1 - ε := sub_nonneg.mpr hε
  calc
    x ^ (2 - ε) = x * x ^ (1 - ε) := by
      rw [show 2 - ε = 1 + (1 - ε) by ring,
        Real.rpow_add_of_nonneg hx (by norm_num) hr, Real.rpow_one]
    _ ≤ x * M ^ (1 - ε) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxM hr) hx

/-- Localize an order approximation to an exact partition with bounded piece
orders. The output still consists of actual subgraphs of the original graph. -/
theorem OrderApproximation.on_partition (happrox : OrderApproximation.{u} K ε)
    (hε : ε ≤ 1) (G : SimpleGraph V) (D : Finset G.Subgraph)
    (hD : IsDecomposition G D) (M : ℕ)
    (horders : ∀ H ∈ D, H.verts.ncard ≤ M) :
    ∃ P : Packing G,
      (P.pieces.card : ℝ) ≤ K * (∑ H ∈ D, (H.verts.ncard : ℝ)) ∧
      (P.residual.edgeFinset.card : ℝ) ≤
        (∑ H ∈ D, (H.verts.ncard : ℝ)) * (M : ℝ) ^ (1 - ε) := by
  have hex (H : G.Subgraph) : ∃ P : Packing H.coe,
      (P.pieces.card : ℝ) ≤ K * H.verts.ncard ∧
      (P.residual.edgeFinset.card : ℝ) ≤ (H.verts.ncard : ℝ) ^ (2 - ε) := by
    simpa only [Set.fintypeCard_eq_ncard] using happrox H.verts H.coe
  choose P hcost hres using hex
  refine ⟨Packing.glue D hD P, ?_, ?_⟩
  · calc
      ((Packing.glue D hD P).pieces.card : ℝ)
        ≤ ∑ H ∈ D, ((P H).pieces.card : ℝ) := by
          exact_mod_cast Packing.glue_card_le D hD P
      _ ≤ ∑ H ∈ D, K * H.verts.ncard := Finset.sum_le_sum fun H _ => hcost H
      _ = K * (∑ H ∈ D, (H.verts.ncard : ℝ)) := (Finset.mul_sum _ _ _).symm
  · calc
      ((Packing.glue D hD P).residual.edgeFinset.card : ℝ)
        ≤ ∑ H ∈ D, ((P H).residual.edgeFinset.card : ℝ) := by
          exact_mod_cast Packing.glue_residual_card_le D hD P
      _ ≤ ∑ H ∈ D, (H.verts.ncard : ℝ) ^ (2 - ε) :=
        Finset.sum_le_sum fun H _ => hres H
      _ ≤ ∑ H ∈ D, (H.verts.ncard : ℝ) * (M : ℝ) ^ (1 - ε) := by
        apply Finset.sum_le_sum
        intro H hH
        exact rpow_two_sub_le (by positivity) (by exact_mod_cast horders H hH) hε
      _ = (∑ H ∈ D, (H.verts.ncard : ℝ)) * (M : ℝ) ^ (1 - ε) :=
        (Finset.sum_mul _ _ _).symm

/-- CFS localization for a graph with no long cycle. All bounds include empty
vertex universes and pieces of order zero. -/
theorem OrderApproximation.of_no_long_cycle (happrox : OrderApproximation.{u} K ε)
    (hK : 0 ≤ K) (hε : ε ≤ 1) (G : SimpleGraph V) {L : ℕ} (hL : 3 ≤ L)
    (hno : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length < L) :
    ∃ P : Packing G,
      (P.pieces.card : ℝ) ≤ 2 * K * Fintype.card V ∧
      (P.residual.edgeFinset.card : ℝ) ≤
        2 * Fintype.card V * (3 * (L : ℝ)) ^ (1 - ε) := by
  obtain ⟨D, hD, horders, hmass⟩ :=
    DFSPartition.exists_decomposition_of_no_long_cycle G hL hno
  obtain ⟨P, hPcost, hPres⟩ := happrox.on_partition hε G D hD (3 * L) horders
  have hmassR : (∑ H ∈ D, (H.verts.ncard : ℝ)) ≤ 2 * Fintype.card V := by
    exact_mod_cast hmass
  refine ⟨P, ?_, ?_⟩
  · calc
      (P.pieces.card : ℝ) ≤ K * (∑ H ∈ D, (H.verts.ncard : ℝ)) := hPcost
      _ ≤ K * (2 * Fintype.card V) := mul_le_mul_of_nonneg_left hmassR hK
      _ = 2 * K * Fintype.card V := by ring
  · have hnonneg : 0 ≤ (3 * (L : ℝ)) ^ (1 - ε) := Real.rpow_nonneg (by positivity) _
    calc
      (P.residual.edgeFinset.card : ℝ)
        ≤ (∑ H ∈ D, (H.verts.ncard : ℝ)) * (3 * (L : ℝ)) ^ (1 - ε) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using hPres
      _ ≤ 2 * Fintype.card V * (3 * (L : ℝ)) ^ (1 - ε) :=
        mul_le_mul_of_nonneg_right hmassR hnonneg

/-- **CFS degree contraction, integer threshold version.** Starting from
`m ≤ nD`, pay at most `(1+2K)n` allowed pieces and retain at most
`2n(3D)^(1-ε)` edges. Every edge is accounted for by `Packing.cover`, with all
paid pieces pairwise disjoint and disjoint from the residual. -/
theorem OrderApproximation.contract_nat (happrox : OrderApproximation.{u} K ε)
    (hK : 0 ≤ K) (hε : ε ≤ 1) (G : SimpleGraph V) {D : ℕ}
    (hD : 3 ≤ D) (hm : G.edgeFinset.card ≤ Fintype.card V * D) :
    ∃ P : Packing G,
      (P.pieces.card : ℝ) ≤ (1 + 2 * K) * Fintype.card V ∧
      (P.residual.edgeFinset.card : ℝ) ≤
        2 * Fintype.card V * (3 * (D : ℝ)) ^ (1 - ε) := by
  obtain ⟨P, hno, hPc⟩ := exists_no_long_cycle_packing_card_le G (by omega) hm
  obtain ⟨Q, hQc, hQr⟩ := happrox.of_no_long_cycle hK hε P.residual hD hno
  refine ⟨P.comp Q, ?_, ?_⟩
  · have hcomp : ((P.comp Q).pieces.card : ℝ) ≤ P.pieces.card + Q.pieces.card := by
      exact_mod_cast P.comp_card_le Q
    have hPcR : (P.pieces.card : ℝ) ≤ Fintype.card V := by exact_mod_cast hPc
    nlinarith
  · simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hQr ⊢
    change (Q.residual.edgeSet.ncard : ℝ) ≤ _
    exact hQr

end CFSApproximation
