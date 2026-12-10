import Submission.D713LightBeds

/-! Elementary integer slack and the split into low- and high-degree rows. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Light
open Finset
open scoped Classical
noncomputable section

theorem slack {t k i j : ℕ} (ht : 1 ≤ t) (hk : k ≤ t) (he : i < j) : k*t^i ≤ t^j := calc
  _ ≤ t*t^i := Nat.mul_le_mul_right _ hk
  _ = t^(i+1) := (pow_succ' ..).symm
  _ ≤ _ := pow_le_pow_right₀ ht he

theorem split_sum {α : Type*} (S : Finset α) (w : α → ℕ) (d cap : ℕ)
    (hi : ∀ z ∈ S, w z ≤ cap) : ∑ z ∈ S, w z ≤ S.card*d + (S.filter fun z ↦ d ≤ w z).card * cap := by
  classical
  let H := S.filter fun z ↦ d ≤ w z
  have sub : H ⊆ S := filter_subset ..
  rw [← sum_sdiff (f := w) sub]
  apply Nat.add_le_add
  · apply (sum_le_card_nsmul (S \ H) w d ?_).trans
    · exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
    · intro z hz; obtain ⟨h,n⟩ := mem_sdiff.mp hz; exact le_of_not_ge fun he ↦ n (mem_filter.mpr ⟨h,he⟩)
  · exact sum_le_card_nsmul H w cap fun z hz ↦ hi z (sub hz)
end
end D713.Pack.Light
