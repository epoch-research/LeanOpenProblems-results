import Submission.LFFloorCount
import Submission.LFDigits
import Submission.LFWordCatalog

/-! # Catalog of the actual digit-label sequences on ordinary progressions -/
namespace Erdos138.LF

open Finset

noncomputable def intCarryWords (k : ℕ) : Finset (Fin k → ℤ) := by
  classical
  exact (carryWords k).image (fun w t => (w t : ℤ))

lemma intCarryWords_card (k : ℕ) : (intCarryWords k).card ≤ (k+2)^12 := by
  classical
  exact card_image_le.trans (card_carryWords_le k)

lemma actualCarryWord_mem {k b : ℕ} (hb : 0 < b) (a d i : ℕ) :
    (fun t : Fin k => (radixCarry b a d i t.val : ℤ)) ∈ intCarryWords k := by
  classical
  have hB : 0 < b^i := pow_pos hb i
  refine mem_image.mpr ⟨(fun t : Fin k => radixCarry b a d i t.val), ?_,rfl⟩
  exact natCarry_mem_carryWords (Nat.mod_lt a hB) (Nat.mod_lt d hB)

noncomputable def actualRadixCatalog (k h M b : ℕ) [NeZero M] : Finset (Fin k → Fin h → ZMod M) :=
  radixWordCatalog k h M b (intCarryWords k)

lemma actualRadixCatalog_card (k h M b : ℕ) [NeZero M] :
    (actualRadixCatalog k h M b).card ≤ (M^2 * (k+2)^24)^h := by
  refine (card_radixWordCatalog k h M b (intCarryWords k)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ?_) _)
  calc
    _ ≤ ((k+2)^12)^2 := Nat.pow_le_pow_left (intCarryWords_card k) 2
    _ = _ := by rw [← pow_mul]

lemma actualRadixCatalog_mem {b M : ℕ} [NeZero M] (hb : 0 < b) (k h a d : ℕ) :
    (fun t : Fin k => digitLabel b h M (a+t.val*d)) ∈ actualRadixCatalog k h M b := by
  apply mem_radixWordCatalog (intCarryWords k) _ (digitLabel b h M a) (digitLabel b h M d)
    (fun i t => (radixCarry b a d i t.val : ℤ)) (fun i _ => actualCarryWord_mem hb a d i)
  intro t i
  simpa only [Int.cast_natCast] using digitLabel_on_AP hb h M a d t.val i

end Erdos138.LF
