import Submission.Bidiagonal

/-! # Scaling and last-coordinate formulas for bidiagonal weights -/

namespace Erdos1
open Matrix Finset

theorem bidWt_scale {d : ℕ} (q : ℤ) (s : Fin d → ℤ) (i : Fin (d+1)) :
    bidWt (fun j => q * s j) i = q^i.val * bidWt s i := by
  induction i using Fin.induction with
  | zero => simp
  | succ i hi =>
    rw [bidWt_succ, bidWt_succ, hi, Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring

theorem bidWt_last {d : ℕ} (s : Fin d → ℤ) :
    bidWt s (Fin.last d) = (-1 : ℤ)^d * ∏ j, s j := by simp [bidWt]

end Erdos1
