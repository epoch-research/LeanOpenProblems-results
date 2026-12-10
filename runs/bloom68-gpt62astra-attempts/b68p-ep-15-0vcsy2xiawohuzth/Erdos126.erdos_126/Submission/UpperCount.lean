import Submission.UpperLevels

/-! The opposite-residue count is at most the equal-residue count on the full
square of a finset. Thus the signed count on the off-diagonal costs at most
one per element, including for even moduli. -/

namespace Erdos126Aux.EnergyUpper

open Finset

private theorem dvd_sum_iff (q x y : ℕ) : q ∣ x + y ↔ (y : ZMod q) = -(x : ZMod q) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, eq_neg_iff_add_eq_zero, add_comm]

private theorem dvd_dist_iff (q x y : ℕ) : q ∣ Nat.dist x y ↔ (y : ZMod q) = (x : ZMod q) := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.modEq_iff_dvd' h]

private def mult (B : Finset ℕ) {q : ℕ} (r : ZMod q) : ℝ :=
  (B.filter fun x : ℕ => (x : ZMod q) = r).card

private theorem count_product (B : Finset ℕ) {q : ℕ} [NeZero q] (g : ZMod q → ZMod q) :
    (∑ xy ∈ B ×ˢ B, if (xy.2 : ZMod q) = g xy.1 then (1 : ℝ) else 0) =
      ∑ r : ZMod q, mult B r * mult B (g r) := by
  rw [sum_product]
  simp only [sum_boole]
  change ∑ x ∈ B, mult B (g x) = _
  rw [← sum_fiberwise B (fun x : ℕ => (x : ZMod q)) (fun x => mult B (g x))]
  refine sum_congr rfl fun r _ => ?_
  calc
    _ = ∑ _x ∈ B.filter (fun x : ℕ => (x : ZMod q) = r), mult B (g r) := by
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2]
    _ = _ := by simp [mult, nsmul_eq_mul]

private theorem sum_level_product_nonpos (B : Finset ℕ) (q : ℕ) [NeZero q] :
    ∑ xy ∈ B ×ˢ B, level q xy ≤ 0 := by
  have hneg : ∑ r : ZMod q, mult B (-r) ^ 2 = ∑ r : ZMod q, mult B r ^ 2 :=
    Equiv.sum_comp (Equiv.neg (ZMod q)) (fun r => mult B r ^ 2)
  have hle : ∑ r : ZMod q, mult B r * mult B (-r) ≤
      ∑ r : ZMod q, (mult B r ^ 2 + mult B (-r) ^ 2) / 2 := by
    apply sum_le_sum
    intro r _
    nlinarith [sq_nonneg (mult B r - mult B (-r))]
  rw [← sum_div, sum_add_distrib, hneg] at hle
  simp only [level, dvd_sum_iff, dvd_dist_iff, sum_sub_distrib, sub_nonpos]
  calc
    _ = ∑ r : ZMod q, mult B r * mult B (-r) := count_product B Neg.neg
    _ ≤ ∑ r : ZMod q, mult B r * mult B r := by simpa [sq] using hle
    _ = _ := (count_product B id).symm

/-- Removing the diagonal increases the signed residue count by at most `B.card`. -/
theorem sum_level_le_card (B : Finset ℕ) (q : ℕ) [NeZero q] :
    ∑ xy ∈ B.offDiag, level q xy ≤ (B.card : ℝ) := by
  have hprod := sum_level_product_nonpos B q
  rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag B)] at hprod
  have hdiag : ∑ _xy ∈ B.diag, (-1 : ℝ) ≤ ∑ xy ∈ B.diag, level q xy := by
    refine sum_le_sum fun xy _ => ?_
    unfold level
    split_ifs <;> norm_num
  simp only [sum_const, nsmul_eq_mul, diag_card, mul_neg, mul_one] at hdiag
  linarith

end Erdos126Aux.EnergyUpper
