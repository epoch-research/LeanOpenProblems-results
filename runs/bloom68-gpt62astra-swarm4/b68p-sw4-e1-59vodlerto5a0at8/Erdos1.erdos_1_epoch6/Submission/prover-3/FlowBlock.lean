import Submission.FlowDet
import Submission.FlowPath
import Submission.FlowHeights
import Submission.FlowCokernel

/-! # A finite group with cheap generators and no low-height short relation

At each leaf set the header cost to `1` for a high score and `2` for a low
score. A positive proportion of high-score leaves saves a fixed factor in
the cokernel order. Ternary relations in this group are signed unit flows
ending at leaves of cost one. -/

namespace DSSCounter.Flow

theorem exists_clearance_block (D : ℤ) :
    ∃ (ι : Type) (_ : Fintype ι) (G : Type) (_ : Fintype G) (_ : AddCommGroup G) (b : ι → G),
    0 < Fintype.card ι ∧ (Fintype.card G : ℝ) ≤ (15/16 : ℝ) * 2 ^ Fintype.card ι ∧
    ∀ z : ι → ℤ, (∀ i, |z i| ≤ 1) → (∑ i, z i • b i) = 0 → z = 0 ∨ D ≤ |∑ i, z i| := by
  classical
  obtain ⟨n, hn⟩ := exists_depth_good D
  let w (j : Leaf n) : ℤ := if D ≤ |1 + score n j| then 1 else 2
  have hw (j : Leaf n) : w j = if D ≤ |1 + score n j| then 1 else 2 := rfl
  have hsum : 0 < (∑ j, w j) := Finset.sum_pos (fun j _ => by dsimp [w]; split <;> decide)
    ⟨root n, Finset.mem_univ _⟩
  let C := haar n w
  have hdet := haar_det n w
  change (2 : ℤ)^n * |C.det| = 2^(2^n-1) * |∑ i, w i| at hdet
  rw [abs_of_pos hsum] at hdet
  have hC : C.det ≠ 0 := by
    intro h
    rw [h, abs_zero, mul_zero] at hdet
    exact (ne_of_lt (mul_pos (by positivity : (0 : ℤ) < 2^(2^n-1)) hsum)) hdet
  obtain ⟨G, fG, gG, b, hcard, hclear⟩ :=
    exists_cokernel_group (Leaf n) C hC D (fun c => haar_clearance D n c w hw)
  refine ⟨Leaf n, inferInstance, G, fG, gG, b, by rw [card_leaf]; positivity, ?_, hclear⟩
  have hn' : (∑ i, w i) * 8 ≤ 15 * 2^n := hn
  have hm : 2^n - 1 + 1 = (2:ℕ)^n := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have hp : (2:ℤ)^(2^n) = 2^(2^n-1) * 2 := by conv_lhs => rw [← hm, pow_succ]
  have hBound : 16 * |C.det| ≤ 15 * (2 : ℤ)^(2^n) := by
    apply (le_of_mul_le_mul_left _ (show (0 : ℤ) < 2^n by positivity))
    calc
      2^n * (16 * |C.det|) = 16 * (2^n * |C.det|) := by ring
      _ = (2^(2^n-1) * 2) * ((∑ i, w i) * 8) := by rw [hdet]; ring
      _ ≤ (2^(2^n-1) * 2) * (15 * 2^n) := by gcongr
      _ = 2^n * (15 * 2^(2^n)) := by rw [hp]; ring
  rw [card_leaf, hcard]
  have hB' : 16 * ((C.det.natAbs : ℕ) : ℝ) ≤ 15 * (2 : ℝ)^(2^n) := by
    exact_mod_cast (show (16:ℤ) * (C.det.natAbs : ℤ) ≤ 15 * 2^(2^n) by
      simpa only [Int.natCast_natAbs] using hBound)
  linarith

end DSSCounter.Flow
