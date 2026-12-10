import Submission.TileData
import Submission.ActivityRoll

/-! # Live digits of a buffered tile -/

namespace Erdos66.Roll.Activity

open Finset

/-- Split a bounded digit into its low and high parts, in that order. -/
private def lowHigh (m n : ℕ) : Fin (m * n) ≃ Fin m × Fin n :=
  (finCongr (Nat.mul_comm m n)).trans (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))

/-- Group the four mixed-radix digits as `(payload, guards)`. -/
private def digitEquiv (t : Tile) : Fin t.radix ≃ (Fin t.p × Fin t.p) × (Fin t.s × Fin t.s) :=
  let split := lowHigh t.p t.s
  (finCongr (pow_two (t.p * t.s))).trans <|
    (lowHigh (t.p * t.s) (t.p * t.s)).trans <|
      (split.prodCongr split).trans (Equiv.prodProdProdComm _ _ _ _)

private theorem digitEquiv_fst (t : Tile) (d : Fin t.radix) :
    (digitEquiv t d).1 = t.payload d := by
  exact Prod.ext (Fin.ext (Nat.mod_mul_right_mod d t.p t.s)) rfl

/-- Every admitted payload allows all `s²` choices of the guard digits. -/
theorem live_card_eq (t : Tile) : (live t.toSlot).card = t.s ^ 2 * t.points.card := by
  let admitted := univ.filter fun d : Fin t.radix => (t.wholeTag d).isSome
  calc
    (live t.toSlot).card = admitted.card := by
      change ((range t.radix).filter fun d => (t.wholeTag d).isSome).card = _
      rw [← image_fin_univ, filter_image, card_image_of_injective _ Fin.val_injective]
    _ = (t.points ×ˢ (univ : Finset (Fin t.s × Fin t.s))).card := by
      apply card_equiv (digitEquiv t)
      intro d
      simp [admitted, digitEquiv_fst]
    _ = _ := by simp [pow_two, Nat.mul_comm]

/-- A good tile has at least the square root of its radix in live digits. -/
theorem radix_le_live_sq (t : Tile) {err} (hg : t.Good err) :
    t.toSlot.r ≤ (live t.toSlot).card ^ 2 := by
  rw [live_card_eq]
  change (t.p * t.s) ^ 2 ≤ (t.s ^ 2 * t.points.card) ^ 2
  apply Nat.pow_le_pow_left
  rw [Nat.mul_comm t.p t.s]
  exact Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) t.s) hg.card_ge

end Erdos66.Roll.Activity
