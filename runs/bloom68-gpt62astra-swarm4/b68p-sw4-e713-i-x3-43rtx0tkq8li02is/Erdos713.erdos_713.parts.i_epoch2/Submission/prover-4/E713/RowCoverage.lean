import Submission.E713.RowTransfer

/-! Global bounds on missing outputs and repeated inputs from total coverage. -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin.RowRounding
noncomputable section
variable {R X : Type*} [Fintype R] [Fintype X] [Nonempty R] [Nonempty X]

/-- Column as a sampling map from row indices to entries. -/
abbrev col (p : R → Equiv.Perm X) (x : X) (r : R) : X := p r x

/-- Total coverage controls both errors, although neither need be small in every column. -/
theorem coverage (p : R → Equiv.Perm X) {δ : ℝ} (hd : 0 ≤ δ)
    (hs : sz X ≤ 2 * sz R) (hr : sz R ≤ (1 + δ) * sz X)
    (hcov : (1 - δ) * sz X ^ 2 ≤ ∑ x, (imageCard p x : ℝ)) :
    av (fun x => missing (col p x)) ≤ δ ∧ av (fun x => extra (col p x)) ≤ 4 * δ := by
  have h : (1 - δ) * sz X ≤ av (fun x => imSize (col p x)) := by
    apply (le_div_iff₀ (sz_pos X)).mpr
    change (1 - δ) * sz X * sz X ≤ ∑ x, (imageCard p x : ℝ)
    simpa only [pow_two, mul_assoc] using hcov
  constructor
  · simp only [missing, av_div, av_sub, av_const]
    apply (div_le_iff₀ (sz_pos X)).mpr
    linarith only [h]
  · simp only [extra, av_div, av_sub, av_const]
    apply (div_le_iff₀ (sz_pos R)).mpr
    linarith only [h, hr, mul_le_mul_of_nonneg_left hs hd]

end
end E713.Latin.RowRounding
