import Submission.PathWords
import Submission.WordSplit

/-! # Paths to a fixed endpoint avoiding a forbidden set -/

namespace Erdos571.Routing

open Finset

/-- In each endpoint fiber `(x, y0)`, forbidding `B` costs at most `#B * b` paths.
The surviving fibers have distinct heads, so their lower bounds add over `X`. -/
theorem pinned_family {V : Type*} [DecidableEq V] (G : SimpleGraph V) {j : ℕ}
    (A : Finset (Word V j)) (X B : Finset V) (y0 : V) (M b : ℕ)
    (hvalid : ∀ p ∈ A, Word.Valid G p) (hX : ∀ x ∈ X, x ∉ B) (hy0 : y0 ∉ B)
    (hfib : ∀ x ∈ X, M ≤ #(A.filter fun p ↦ p.ends = (x, y0)))
    (hpin : ∀ x ∈ X, ∀ z ∈ B, #(A.filter fun p ↦ p.ends = (x, y0) ∧ p.Through z) ≤ b) :
    ∃ P ⊆ A, (M - #B * b) * #X ≤ #P ∧
      ∀ p ∈ P, Word.Valid G p ∧ p 0 ∈ X ∧ p (Fin.last j) = y0 ∧
        ∀ i : Fin (j + 1), p i ∉ B := by
  let P := A.filter fun p ↦ p.ends.1 ∈ X ∧ p.ends.2 = y0 ∧ ∀ i, p i ∉ B
  refine ⟨P, filter_subset .., ?_, fun p hp ↦ ⟨hvalid p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩⟩
  refine mul_card_image_le_card_of_maps_to (f := fun p : Word V j ↦ p 0)
    (fun p hp ↦ (mem_filter.mp hp).2.1) _ ?_
  intro x hx
  let C := P.filter fun p ↦ p 0 = x
  let pin (z : V) := A.filter fun p ↦ p.ends = (x, y0) ∧ p.Through z
  have hcover : (A.filter fun p ↦ p.ends = (x, y0)) ⊆ C ∪ B.biUnion pin := by
    intro p hp
    obtain ⟨hpA, he⟩ := mem_filter.mp hp
    obtain ⟨h₀, hj⟩ := Prod.mk.inj he
    by_cases hs : ∀ i, p i ∉ B
    · have hhead : p 0 ∈ X := h₀.symm ▸ hx
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hhead, hj, hs⟩, h₀⟩)
    · obtain ⟨i, hi⟩ : ∃ i, p i ∈ B := by simpa using hs
      -- Neither endpoint is forbidden, so the occurrence at `i` is interior.
      have hi₀ : i ≠ 0 := by rintro rfl; exact hX x hx (h₀ ▸ hi)
      have hij : i ≠ Fin.last j := by rintro rfl; exact hy0 (hj ▸ hi)
      exact mem_union_right _ <| mem_biUnion.mpr ⟨p i, hi, mem_filter.mpr
        ⟨hpA, he, i, Fin.pos_iff_ne_zero.mpr hi₀, Fin.val_lt_last hij, rfl⟩⟩
  have hloss : #(B.biUnion pin) ≤ #B * b := calc
    _ ≤ ∑ z ∈ B, #(pin z) := card_biUnion_le
    _ ≤ ∑ _z ∈ B, b := sum_le_sum (hpin x hx)
    _ = _ := by simp
  exact Nat.sub_le_of_le_add <| calc
    M ≤ #(A.filter fun p ↦ p.ends = (x, y0)) := hfib x hx
    _ ≤ #(C ∪ B.biUnion pin) := card_le_card hcover
    _ ≤ #C + #(B.biUnion pin) := card_union_le ..
    _ ≤ #C + #B * b := Nat.add_le_add_left hloss _

end Erdos571.Routing
