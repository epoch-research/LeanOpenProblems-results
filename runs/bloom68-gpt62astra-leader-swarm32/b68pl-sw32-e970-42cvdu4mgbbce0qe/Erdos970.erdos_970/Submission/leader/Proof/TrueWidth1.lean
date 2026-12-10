import Submission.Proof.SignedRow15

/-! The two prime-bank width prices in exactly the raw Selberg normalization. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace TrueWidth1
open Finset Filter Real Erdos970.Row15

/-- This is the *unclipped* width used only for moment prices. The physical
row discrepancy uses `Row15.clip` instead. -/
def Paid (D : ℕ → ℝ) (K : ℕ) : Prop :=
  (∀ k < K, 0 ≤ D k) ∧ (∀ k < 499,D k=1) ∧
    (∑ k ∈ range K, (D k * (((k:ℝ)+1)/500))/500) ≤ 758/1000 ∧
    (∑ k ∈ range K, (D k * exp (2*(k:ℝ)/500))/500) ≤ 15

/-- The normalization writes both factors `1/500` inside the first sum and
`1/500` inside the second, just as in `MidRows1.Uniform`. -/
theorem real_paid : ∀ᶠ w:ℝ in atTop, ∀ K:ℕ, Paid (D w) K := by
  filter_upwards [mid_width] with w h K
  obtain ⟨hm,he⟩ := h.2.2 K
  refine ⟨fun k _ => h.1 k,h.2.1,?_,?_⟩
  · convert hm using 1
    · rw [Finset.sum_div]; apply sum_congr rfl; intro k hk
      change _ = (((k:ℝ)+1)*D w k)/(500:ℝ)^2
      ring
    · norm_num
  · convert he using 1
    rw [Finset.sum_div]; apply sum_congr rfl; intro k hk
    change _ = exp (2/(500:ℝ)*k)*D w k/500
    ring_nf

/-- Power-grid pullback, simultaneously at every truncation `K`. -/
theorem base_paid (m:ℕ) (hm:m≠0) :
    ∀ᶠ b:ℕ in atTop, ∀ K:ℕ, Paid (D ((b^m:ℕ):ℝ)) K :=
  ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    (tendsto_pow_atTop hm : Tendsto (fun b:ℕ => b^m) atTop atTop)).eventually real_paid

end TrueWidth1
