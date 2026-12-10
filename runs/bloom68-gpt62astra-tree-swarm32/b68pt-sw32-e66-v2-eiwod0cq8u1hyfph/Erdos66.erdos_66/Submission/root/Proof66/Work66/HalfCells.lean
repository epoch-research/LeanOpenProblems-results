import Submission.Proof66.Work66.CellGeometry

/-! Center exception for conditioning on the upper cells in an equal-stage representation. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Layout.Geometry
open Finset

/-- For `a ≤ b` the unexceptional endpoints are in two *disjoint* sets of cell keys
(the lower cells strictly below `cell (n/2)`, and the upper cells at or above `cell (n/2)`). -/
theorem split_at_center (L : Layout) (i : ℕ) {a b n : ℕ} (hs : a+b=n) (hab : a≤b) :
    (L.cell i a < L.cell i (n/2) ∧ L.cell i (n/2) ≤ L.cell i b) ∨
    (L.cell i a = L.cell i (n/2) ∧ L.cell i b ∈ ({L.cell i (n - L.cell i (n/2)*L.M i),
      L.cell i (n - L.cell i (n/2)*L.M i) - 1} : Finset ℕ)) := by
  have ha : L.cell i a ≤ L.cell i (n/2) := Nat.div_le_div_right (by omega : a ≤ n/2)
  have hb : L.cell i (n/2) ≤ L.cell i b := Nat.div_le_div_right (by omega : n/2 ≤ b)
  rcases ha.lt_or_eq with h | h
  · exact Or.inl ⟨h, hb⟩
  · refine Or.inr ⟨h, ?_⟩
    have H := neighbors L (i:=i) (j:=i) le_rfl (show a≤n by omega)
    rwa [h, show n-a=b by omega] at H

/-- The exceptional half-center cell contributes at most two cell pairs to a target, even
when the opposite endpoint is allowed to be in a different cell. -/
theorem card_center_partners (L : Layout) (i n : ℕ) (B : Finset ℕ)
    (h : ∀ g ∈ B, ∃ a b, a+b = n ∧ a ≤ b ∧ L.cell i a = L.cell i (n/2) ∧ L.cell i b=g) :
    B.card ≤ 2 := by
  let z := L.cell i (n - L.cell i (n/2)*L.M i)
  apply le_trans (card_le_card (t:=({z,z-1} : Finset ℕ)) ?_)
  · simpa using card_insert_le z ({z-1} : Finset ℕ)
  · intro g hg
    obtain ⟨a,b,hn,hab,ha,rfl⟩ := h g hg
    rcases split_at_center L i hn hab with h | h
    · omega
    · exact h.2

end E66.Layout.Geometry
