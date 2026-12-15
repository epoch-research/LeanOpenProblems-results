import Submission.Log
/-! Frequencies in the short shift kernel. -/
noncomputable section
namespace E821
open Finset

def freq (Q : ℕ) := (Icc 1 Q ×ˢ range Q).filter (fun z => z.2 < z.1 ∧ Nat.Coprime z.2 z.1)

def ratf (z : ℕ × ℕ) : ℝ := (z.2 : ℝ) / z.1

def filt (Q R w : ℕ) : ℂ := (∑ z ∈ freq Q, e ((w:ℝ) * ratf z)) / (R:ℂ)

def filtFT (Q R : ℕ) (x : ℝ) : ℂ := ∑ w ∈ Icc 1 R, filt Q R w * e ((w:ℝ)*x)

lemma freq_card (Q : ℕ) : (freq Q).card ≤ Q^2 := by
  refine (card_filter_le _ _).trans ?_
  simp [sq]
lemma filt_bound (Q R w : ℕ) : ‖filt Q R w‖ ≤ (Q:ℝ)^2 / R := by
  rw [filt, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (norm_sum_le _ _) ?_
  simpa using (show ((freq Q).card:ℝ) ≤ (Q:ℝ)^2 by exact_mod_cast freq_card Q)
end E821
