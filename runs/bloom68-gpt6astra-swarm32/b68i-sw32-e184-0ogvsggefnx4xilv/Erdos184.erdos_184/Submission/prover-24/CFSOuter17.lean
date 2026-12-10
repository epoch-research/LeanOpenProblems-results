import Submission.CFSVertexPartition17
import Submission.CFSOrderNumerics
import Submission.CFSEventual

/-!
# From strong-expander packings to an order approximation

The input is a genuine packing theorem on each expanding induced block, at one
common natural parameter `m`. Sparse cuts remain actual residual edges; all
paid pieces are lifted injectively into the original graph. The fixed numerical
cutoff then supplies the order approximation on all finite graphs.

The local expander packing theorem remains an explicit input to this module.
-/

open scoped BigOperators

namespace CFSApproximation

open SimpleGraph

universe u

open Classical in
/-- Sparse-cut assembly at a common natural parameter. The local hypothesis is
only used on the actual induced blocks, with their actual vertex cardinalities. -/
theorem exists_packing_of_expander_packing {K : ℝ}
    (hlocal : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) (m : ℕ),
      4 ≤ m → Fintype.card W ≤ m ^ 9 →
      SparseCutPartition21.Expands H (8 * (m : ℝ) ^ 8) Finset.univ →
      ∃ Q : Packing H,
        (Q.pieces.card : ℝ) ≤ K * Fintype.card W ∧
        (Q.residual.edgeFinset.card : ℝ) ≤ 2 * (Fintype.card W : ℝ) ^ 2 / (m : ℝ))
    {V : Type u} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (hm : 4 ≤ m) (hn : Fintype.card V ≤ m ^ 9) :
    ∃ R : Packing G,
      (R.pieces.card : ℝ) ≤ K * Fintype.card V ∧
      (R.residual.edgeFinset.card : ℝ) ≤
        8 * (Fintype.card V : ℝ) * (m : ℝ) ^ 8 * (Nat.log 2 (Fintype.card V) : ℝ) +
          2 * (Fintype.card V : ℝ) ^ 2 / (m : ℝ) := by
  classical
  obtain ⟨P, hPexpand, hPcut, _, _, _⟩ :=
    SparseCutPartition21.exists_expanding_partition_univ G (8 * (m : ℝ) ^ 8)
      (by positivity)
  have hblock (B : P.parts) :
      ∃ Q : Packing (G.induce (B.val : Set V)),
        (Q.pieces.card : ℝ) ≤ K * Fintype.card (B.val : Set V) ∧
        (Q.residual.edgeFinset.card : ℝ) ≤
          2 * (Fintype.card (B.val : Set V) : ℝ) ^ 2 / (m : ℝ) := by
    apply hlocal (B.val : Set V) (G.induce (B.val : Set V)) m hm
    · exact (Fintype.card_subtype_le _).trans hn
    · convert (hPexpand B.val B.property).induce using 1

  choose Q hQpaid hQres using hblock
  refine ⟨Packing.glueVertexPartition G P Q, ?_, ?_⟩
  · calc
      ((Packing.glueVertexPartition G P Q).pieces.card : ℝ) ≤
          ∑ B : P.parts, ((Q B).pieces.card : ℝ) := by
        exact_mod_cast Packing.glueVertexPartition_card_le G P Q
      _ ≤ ∑ B : P.parts, K * (Fintype.card (B.val : Set V) : ℝ) :=
        Finset.sum_le_sum (fun B _ => hQpaid B)
      _ = K * Fintype.card V := by
        rw [← Finset.mul_sum, sum_card_parts_univ_real P]
  · have hm0 : (0 : ℝ) ≤ m := by positivity
    have hres : ((Packing.glueVertexPartition G P Q).residual.edgeFinset.card : ℝ) ≤
        (SparseCutPartition21.removedEdges G P).card +
          ∑ B : P.parts, ((Q B).residual.edgeFinset.card : ℝ) := by
      exact_mod_cast Packing.glueVertexPartition_residual_card_le G P Q
    have hsum : (∑ B : P.parts,
        2 * (Fintype.card (B.val : Set V) : ℝ) ^ 2 / (m : ℝ)) ≤
          2 * (Fintype.card V : ℝ) ^ 2 / (m : ℝ) := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_sq_card_parts_univ_le P) (by norm_num)) hm0
    have hcut : ((SparseCutPartition21.removedEdges G P).card : ℝ) ≤
        8 * (Fintype.card V : ℝ) * (m : ℝ) ^ 8 *
          (Nat.log 2 (Fintype.card V) : ℝ) := by
      push_cast at hPcut
      nlinarith [hPcut]
    exact hres.trans (add_le_add hcut
      ((Finset.sum_le_sum (fun B _ => hQres B)).trans hsum))

open Classical in
/-- The scalar cutoff converts the exact sparse-cut assembly into the requested
power-saving residual bound at every sufficiently large order. -/
theorem exists_cutoff_packing_of_expander_packing {K : ℝ}
    (hlocal : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) (m : ℕ),
      4 ≤ m → Fintype.card W ≤ m ^ 9 →
      SparseCutPartition21.Expands H (8 * (m : ℝ) ^ 8) Finset.univ →
      ∃ Q : Packing H,
        (Q.pieces.card : ℝ) ≤ K * Fintype.card W ∧
        (Q.residual.edgeFinset.card : ℝ) ≤ 2 * (Fintype.card W : ℝ) ^ 2 / (m : ℝ)) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), N ≤ Fintype.card V →
        ∃ R : Packing G,
          (R.pieces.card : ℝ) ≤ K * Fintype.card V ∧
          (R.residual.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ (19 / 10 : ℝ) := by
  obtain ⟨N, hN, hbound⟩ := CFSOrderNumerics.exists_cutoff_coefficients 8 2 0
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨N, hN, ?_⟩
  intro V inst G hn
  obtain ⟨R, hpaid, hres⟩ := exists_packing_of_expander_packing hlocal G
    (CFSOrderNumerics.m (Fintype.card V)) (CFSOrderNumerics.four_le_m _)
    (CFSOrderNumerics.le_m_pow_nine _)
  refine ⟨R, hpaid, hres.trans ?_⟩
  simpa only [zero_mul, add_zero] using hbound (Fintype.card V) hn

open Classical in
/-- Complete outer reduction. All cut, lifting, cardinality, asymptotic, and
small-order obligations are discharged. Only the local expander theorem is an input. -/
theorem exists_orderApproximation_of_expander_packing {K : ℝ}
    (hlocal : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) (m : ℕ),
      4 ≤ m → Fintype.card W ≤ m ^ 9 →
      SparseCutPartition21.Expands H (8 * (m : ℝ) ^ 8) Finset.univ →
      ∃ Q : Packing H,
        (Q.pieces.card : ℝ) ≤ K * Fintype.card W ∧
        (Q.residual.edgeFinset.card : ℝ) ≤ 2 * (Fintype.card W : ℝ) ^ 2 / (m : ℝ)) :
    ∃ K' : ℝ, 0 ≤ K' ∧ OrderApproximation.{u} K' (1 / 10) := by
  obtain ⟨N, _, hlarge⟩ := exists_cutoff_packing_of_expander_packing hlocal
  apply exists_orderApproximation_of_cutoff N
  intro W inst H hW
  obtain ⟨P, hpaid, hres⟩ := hlarge W H hW
  refine ⟨P, hpaid, ?_⟩
  convert hres using 1
  norm_num

end CFSApproximation
