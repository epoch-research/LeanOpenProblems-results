import Submission.E773.Base

/-! The matched-slot telescope and the exact cost of normalizing its two bounded slots. -/
noncomputable section
namespace E773
open Finset Complex

lemma tradeForm_matched_telescope (Y : ℕ) (f g k : Wave) :
    tradeForm Y f f f f - tradeForm Y g k g k =
      tradeForm Y (f-g) f f f + tradeForm Y g f (f-g) f +
      tradeForm Y g (f-k) g f + tradeForm Y g k g (f-k) := by
  classical
  unfold tradeForm axis
  simp only [← add_div, ← sub_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply congrArg (fun z : ℂ => z / _)
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
  apply congrArg (fun z : ℂ => z / _)
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  unfold starTerm
  split
  · simp only [Pi.sub_apply]; ring
  · ring

/-- Constant rescaling of any subset of the four slots. -/
lemma tradeForm_smul_all (Y : ℕ) (a b c d : ℂ) (f g h k : Wave) :
    tradeForm Y (a • f) (b • g) (c • h) (d • k) =
      (a*b*c*d) * tradeForm Y f g h k := by
  classical
  unfold tradeForm axis
  simp only [← mul_div_assoc, Finset.mul_sum]
  apply congrArg (fun z : ℂ => z / _)
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
  apply congrArg (fun z : ℂ => z / _)
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  unfold starTerm
  split
  · simp only [Pi.smul_apply, smul_eq_mul]; ring
  · simp

/-- One scalar multiplies just the costs of slots 1 and 3 in the two expensive replacements. -/
lemma tradeForm_smul_13 (Y : ℕ) (a : ℂ) (g h k : Wave) :
    tradeForm Y (a • g) h (a • g) k = a^2 * tradeForm Y g h g k := by
  simpa using tradeForm_smul_all Y a 1 a 1 g h g k |>.trans (by simp [pow_two])

lemma tradeForm_matched_error {Y : ℕ} {f g k : Wave} {e₁ e₃ e₂ e₄ : ℝ}
    (h₁ : ‖tradeForm Y (f-g) f f f‖ ≤ e₁) (h₃ : ‖tradeForm Y g f (f-g) f‖ ≤ e₃)
    (h₂ : ‖tradeForm Y g (f-k) g f‖ ≤ e₂) (h₄ : ‖tradeForm Y g k g (f-k)‖ ≤ e₄) :
    (tradeForm Y g k g k).re - (e₁ + e₃ + e₂ + e₄) ≤ (tradeForm Y f f f f).re := by
  have h := congrArg Complex.re (tradeForm_matched_telescope Y f g k)
  simp only [Complex.sub_re, Complex.add_re] at h
  have negle (z : ℂ) : - ‖z‖ ≤ z.re := neg_le_of_abs_le (Complex.abs_re_le_norm z)
  linarith only [h, h₁, h₃, h₂, h₄, negle (tradeForm Y (f-g) f f f),
    negle (tradeForm Y g f (f-g) f), negle (tradeForm Y g (f-k) g f), negle (tradeForm Y g k g (f-k))]

end E773
