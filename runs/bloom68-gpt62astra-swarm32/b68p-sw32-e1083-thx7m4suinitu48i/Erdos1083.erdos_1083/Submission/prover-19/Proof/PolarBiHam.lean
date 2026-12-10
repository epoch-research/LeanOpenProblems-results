import Submission.Proof.Work.HamPartition

/-! # One polynomial partition for endpoint and edge labels

Two copies of `X ×ˢ E` give the two counting measures equal total mass without
requiring their locations to be distinct. One ordinary partition of those labels
therefore controls both measures in every strict sign cell of the same factors.
-/

namespace Polar24

open Finset HamCut.Partition
open scoped Classical

universe u

/-- Apply the block partition to the subtype of a finset, then count in the ambient type. -/
private theorem exists_finset_blocks (oracle : SandwichOracle.{u}) {α : Type u} {h : ℕ}
    (hd : 0 < h) (A : Finset α) (p : α → Point h) (k : ℕ) :
    ∃ F : Fin (h * k) → Poly h, (∏ i, F i) ≠ 0 ∧
      (∏ i, F i).totalDegree ≤ 2 * h ^ 2 * 2 ^ k ∧
      ∀ s : Fin (h * k) → Bool, 2 ^ (h * k) * (A.filter fun a => InSignCell F s (p a)).card ≤ A.card := by
  obtain ⟨F, hF, hdeg, hcell⟩ := HamCut.Partition.exists_sign_partition_blocks oracle hd
    (fun a : A => p a.val) k
  refine ⟨F, hF, hdeg, fun s => ?_⟩
  rw [Nat.mul_comm]
  apply (Nat.le_div_iff_mul_le (by positivity)).mp
  simpa only [cellLabels, univ_eq_attach, filter_attach (fun a => InSignCell F s (p a)),
    card_map, card_attach, Fintype.card_coe] using hcell s

/-- Discard the other summand and cancel its positive replication factor. -/
private theorem caps_of_joint_cap {T m n a b : ℕ} (hm : 0 < m) (hn : 0 < n)
    (H : T * (a * n + m * b) ≤ 2 * (m * n)) : T * a ≤ 2 * m ∧ T * b ≤ 2 * n := by
  refine ⟨Nat.le_of_mul_le_mul_right ?_ hn, Nat.le_of_mul_le_mul_left ?_ hm⟩
  · simpa only [Nat.mul_assoc] using (Nat.mul_le_mul_left T (Nat.le_add_right _ _)).trans H
  · simpa only [Nat.mul_left_comm] using (Nat.mul_le_mul_left T (Nat.le_add_left _ _)).trans H

/-- A single nonzero polynomial product with simultaneous strict-cell bounds for two finsets
of labels. The location maps may repeat points, even across the two finsets. -/
theorem exists_bi_sign_cut (oracle : SandwichOracle.{u}) {h : ℕ} (hd : 0 < h)
    {α β : Type u} (X : Finset α) (E : Finset β) (x : α → Fin h → ℝ) (e : β → Fin h → ℝ) (k : ℕ) :
    ∃ F : Fin (h * k) → MvPolynomial (Fin h) ℝ, (∏ i, F i) ≠ 0 ∧
      (∏ i, F i).totalDegree ≤ 2 * h ^ 2 * 2 ^ k ∧
      ∀ s : Fin (h * k) → Bool,
        2 ^ (h * k) * (X.filter fun p => InSignCell F s (x p)).card ≤ 2 * X.card ∧
        2 ^ (h * k) * (E.filter fun p => InSignCell F s (e p)).card ≤ 2 * E.card := by
  by_cases hX : X = ∅
  · subst X
    obtain ⟨F, hF, hdeg, hc⟩ := exists_finset_blocks oracle hd E e k
    exact ⟨F, hF, hdeg, fun s => ⟨by simp, (hc s).trans (by omega)⟩⟩
  by_cases hE : E = ∅
  · subst E
    obtain ⟨F, hF, hdeg, hc⟩ := exists_finset_blocks oracle hd X x k
    exact ⟨F, hF, hdeg, fun s => ⟨(hc s).trans (by omega), by simp⟩⟩
  let L := (X ×ˢ E).disjSum (X ×ˢ E)
  let loc : (α × β) ⊕ (α × β) → Point h := Sum.elim (fun p => x p.1) (fun p => e p.2)
  obtain ⟨F, hF, hdeg, hc⟩ := exists_finset_blocks oracle hd L loc k
  refine ⟨F, hF, hdeg, fun s => ?_⟩
  let Xs := X.filter fun p => InSignCell F s (x p)
  let Es := E.filter fun p => InSignCell F s (e p)
  have cell : (L.filter fun p => InSignCell F s (loc p)) = (Xs ×ˢ E).disjSum (X ×ˢ Es) := by
    ext (p | p) <;> simp [L, loc, Xs, Es] <;> tauto
  have joint := hc s
  rw [cell] at joint
  apply caps_of_joint_cap (card_pos.mpr (nonempty_iff_ne_empty.mpr hX))
    (card_pos.mpr (nonempty_iff_ne_empty.mpr hE))
  simpa only [L, card_disjSum, card_product, two_mul] using joint

end Polar24
