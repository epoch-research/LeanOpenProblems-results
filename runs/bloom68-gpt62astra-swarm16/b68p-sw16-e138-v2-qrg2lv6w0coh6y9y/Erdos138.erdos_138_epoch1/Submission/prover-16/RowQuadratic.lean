import Submission.RowParam
/-! # Quadratic profiles over contiguous rows -/

namespace Erdos138.RowParam

open Finset

/-- Parametrize an integer observable which is quadratic along a contiguously traversed row.
The law `hr` is given at the original time indices, so its coefficient may depend on the
starting position, but `E` is common to the whole word. -/
theorem quadratic_profile {α : Type*} [DecidableEq α] {k q : ℕ} (f : Fin k → α)
    (rad : Fin k → ℤ) (E : ℤ) (hq : 0 < q)
    (hrows : ∀ z : α, ∃ r lo hi : ℕ, ∀ t : Fin k,
      f t = z ↔ t.val % q = r ∧ lo ≤ t.val / q ∧ t.val / q < hi)
    (hr : ∀ s : Fin k, ∃ B : ℤ, ∀ (t : Fin k) (j : ℤ),
      (t.val : ℤ) = s.val + (q : ℤ) * j → f t = f s →
      rad t = rad s + B*j + E*j^2) :
    ∀ z ∈ univ.image f,
      let R := univ.filter (fun t : Fin k => f t = z)
      ∃ T B : ℤ, ∃ e : Fin R.card ≃ ↥R,
        ∀ j : Fin R.card, rad (e j).val = T + B*(j.val : ℤ) + E*(j.val : ℤ)^2 := by
  intro z hz R
  obtain ⟨e, b, hb⟩ := row_equiv f hq hrows z
  have hex : R.Nonempty := by
    obtain ⟨t,_,ht⟩ := mem_image.mp hz
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  let zero : Fin R.card := ⟨0, Finset.card_pos.mpr hex⟩
  let s : Fin k := (e zero).val
  obtain ⟨B,hs⟩ := hr s
  refine ⟨rad s,B,e,fun j => hs (e j).val (j.val:ℤ) ?_ ?_⟩
  · have hb0 := hb zero
    change s.val = b + q * 0 at hb0
    simp only [hb j, hb0, mul_zero, add_zero, Nat.cast_add, Nat.cast_mul]
  · exact (mem_filter.mp (e j).property).2.trans (mem_filter.mp (e zero).property).2.symm

end Erdos138.RowParam
