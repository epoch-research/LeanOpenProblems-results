import Submission.Proof.HeightCalibrateFinish

namespace HeightCalibrate
open Finset Slots
noncomputable section
open scoped Classical
variable {E : Type*}
/-- Use the *other* projection on a dense bad list. Its intrinsic AB upper
bound needs to hold at just one of those same sites. No lower bound for AB on
the original full table is assumed. The two callbacks are supplied by the
zero-erasure instance of the very same one-pass theorem. -/
theorem lost (Z : Finset E) (ab ac bc : E → ℕ) (j C : ℕ) (hC : 1 ≤ C)
    (high : ∀ e ∈ Z, j ≤ ab e)
    (pass : ∀ side ∈ ({ac,bc} : Finset (E → ℕ)), ∀ B ⊆ Z, B.Nonempty → Z.card ≤ 4*B.card →
      ∀ m, (∀ e ∈ B, side e ≤ m) → ∃ e ∈ B, ab e ≤ C*m) :
    ∃ G ⊆ Z, Z.card ≤ 2*G.card ∧ ∀ e ∈ G, j ≤ C*ab e ∧ j ≤ C*ac e ∧ j ≤ C*bc e := by
  let bad (w : E → ℕ) := Z.filter (fun e => C*w e < j)
  let G := Z.filter (fun e => j ≤ C*ac e ∧ j ≤ C*bc e)
  have thin (w : E → ℕ) (hw : w ∈ ({ac,bc} : Finset _)) : Z.Nonempty → 4*(bad w).card < Z.card := by
    intro hz; by_contra! dense
    have pos : (bad w).Nonempty := card_pos.mp (by have := card_pos.mpr hz; omega)
    obtain ⟨v,hv,mx⟩ := (bad w).exists_max_image w pos
    obtain ⟨e,he,lo⟩ := pass w hw (bad w) (filter_subset ..) pos dense _ mx
    exact ((high e (mem_filter.mp he).1).trans lo).not_gt (mem_filter.mp hv).2
  refine ⟨G,filter_subset ..,?_,?_⟩
  · rcases Z.eq_empty_or_nonempty with h|h; · simp [h]
    have a := thin ac (by simp) h; have b := thin bc (by simp) h
    have rem := cover₂ (S := Z \ G) (A := bad ac) (B := bad bc) (by intro e he; simp only [mem_sdiff,G,bad,mem_filter] at *; by_cases hx : j ≤ C*ac e <;> simp_all)
    have eq := card_sdiff_add_card_eq_card (filter_subset .. : G ⊆ Z); change (Z \ G).card + G.card = Z.card at eq; omega
  · intro e he; have h := mem_filter.mp he
    exact ⟨(high _ h.1).trans (Nat.le_mul_of_pos_left _ hC),h.2⟩
end
end HeightCalibrate
