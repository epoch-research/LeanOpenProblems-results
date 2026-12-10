import FormalConjecturesUtil

/-! # A core of a weighted bipartite graph -/

namespace Erdos571.Upper

variable {α β : Type*}

private def DensePair (X : Finset α) (Y : Finset β) (mass : α → β → ℕ)
    (l : α → ℕ) (r : β → ℕ) (M : ℕ) : Prop :=
  M * ((∑ x ∈ X, l x) + ∑ y ∈ Y, r y) < ∑ x ∈ X, ∑ y ∈ Y, mass x y

variable {X : Finset α} {Y : Finset β} {mass : α → β → ℕ} {l : α → ℕ} {r : β → ℕ} {M : ℕ}

private theorem DensePair.swap (hd : DensePair X Y mass l r M) :
    DensePair Y X (fun y x => mass x y) r l M := by
  unfold DensePair at *
  rwa [add_comm, Finset.sum_comm] at hd

/-- Erasing a row with at most `M` positive entries loses at most `M * l x` mass. -/
private theorem DensePair.erase_left [DecidableEq α] {x : α} (hd : DensePair X Y mass l r M)
    (hx : x ∈ X) (hcap : ∀ y ∈ Y, mass x y ≤ l x)
    (hdeg : (Y.filter (0 < mass x ·)).card ≤ M) : DensePair (X.erase x) Y mass l r M := by
  let s := Y.filter (0 < mass x ·)
  have hloss : ∑ y ∈ Y, mass x y ≤ M * l x := calc
    ∑ y ∈ Y, mass x y = ∑ y ∈ s, mass x y :=
      (Finset.sum_filter_of_ne (fun _ _ => Nat.pos_of_ne_zero)).symm
    _ ≤ s.card • l x := s.sum_le_card_nsmul _ _ fun y hy => hcap y (Finset.mem_filter.mp hy).1
    _ = s.card * l x := Nat.nsmul_eq_mul _ _
    _ ≤ M * l x := Nat.mul_le_mul_right _ hdeg
  unfold DensePair at hd ⊢
  rw [← Finset.sum_erase_add X l hx, add_right_comm _ (l x), Nat.mul_add,
    ← Finset.sum_erase_add X (fun i => ∑ j ∈ Y, mass i j) hx] at hd
  exact Nat.lt_of_add_lt_add_right (hd.trans_le (Nat.add_le_add_left hloss _))

/-- If the total mass exceeds `M` times the sum of the vertex caps, there is a nonempty
subrectangle in which every vertex has at least `M` distinct positive-mass neighbors. -/
theorem weighted_bipartite_core [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (mass : α → β → ℕ) (l : α → ℕ) (r : β → ℕ) (M : ℕ)
    (hl : ∀ x ∈ X, ∀ y ∈ Y, mass x y ≤ l x) (hr : ∀ x ∈ X, ∀ y ∈ Y, mass x y ≤ r y)
    (hdense : M * ((∑ x ∈ X, l x) + ∑ y ∈ Y, r y) < ∑ x ∈ X, ∑ y ∈ Y, mass x y) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, X'.Nonempty ∧ Y'.Nonempty ∧
      (∀ x ∈ X', M ≤ (Y'.filter (0 < mass x ·)).card) ∧
      (∀ y ∈ Y', M ≤ (X'.filter (fun x => 0 < mass x y)).card) := by
  -- Descend in the well-founded inclusion order on pairs of finsets.
  let good (p : Finset α × Finset β) := DensePair p.1 p.2 mass l r M
  obtain ⟨⟨A, B⟩, ⟨hAX, hBY⟩, hmin⟩ := exists_minimal_le_of_wellFoundedLT good (X, Y) hdense
  have hd : DensePair A B mass l r M := hmin.prop
  refine ⟨A, hAX, B, hBY, ?_, ?_, ?_, ?_⟩
  · apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [DensePair] at hd
  · apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [DensePair] at hd
  · intro x hx
    apply le_of_not_gt
    intro hdeg
    exact hmin.not_prop_of_lt (Prod.mk_lt_mk_iff_left.mpr (Finset.erase_ssubset hx))
      (hd.erase_left hx (fun y hy => hl x (hAX hx) y (hBY hy)) hdeg.le)
  · intro y hy
    apply le_of_not_gt
    intro hdeg
    exact hmin.not_prop_of_lt (Prod.mk_lt_mk_iff_right.mpr (Finset.erase_ssubset hy))
      ((hd.swap.erase_left hy (fun x hx => hr x (hAX hx) y (hBY hy)) hdeg.le).swap)

end Erdos571.Upper
