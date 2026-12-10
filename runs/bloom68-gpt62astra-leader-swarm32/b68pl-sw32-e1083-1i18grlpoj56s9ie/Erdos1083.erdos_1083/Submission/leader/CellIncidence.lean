import Mathlib

/-! # A finite open-cell point--line bound

The off-wall contribution in a polynomial partition is estimated here using
only incidence uniqueness, the per-cell point bound and the number of cells
visited by the objects. -/

namespace Erdos1083.CellIncidence

open scoped BigOperators Finset

variable {α κ ι : Type*}

private theorem sq_sub_one_le_offDiag_card (S : Finset α) :
    (S.card - 1)^2 ≤ S.offDiag.card := by
  rw [Finset.offDiag_card]
  cases h : S.card with
  | zero => simp
  | succ m => simp [Nat.succ_mul, pow_two]; exact Nat.mul_le_mul_left _ (Nat.le_succ m)

theorem sum_line_surpluses_sq (P : Finset α) (L : Finset ι) (A : ι → Finset α)
    (hsubset : ∀ l ∈ L, A l ⊆ P)
    (hpair : ∀ l ∈ L, ∀ l' ∈ L, ∀ x ∈ A l, ∀ y ∈ A l, x ≠ y →
      x ∈ A l' → y ∈ A l' → l = l') :
    ∑ l ∈ L, ((A l).card - 1)^2 ≤ P.card ^ 2 := by
  classical
  let T (l : ι) := (A l).offDiag
  have hdis : (L : Set ι).PairwiseDisjoint T := by
    intro l hl l' hl' hne
    refine Finset.disjoint_left.mpr ?_
    intro xy h h'
    obtain ⟨hx,hy,hne'⟩ := Finset.mem_offDiag.mp h
    obtain ⟨hx',hy',-⟩ := Finset.mem_offDiag.mp h'
    exact hne (hpair _ hl _ hl' _ hx _ hy hne' hx' hy')
  have hTU : L.biUnion T ⊆ P ×ˢ P := by
    intro xy h
    obtain ⟨l,hl,ht⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hx,hy,-⟩ := Finset.mem_offDiag.mp ht
    exact Finset.mem_product.mpr ⟨hsubset l hl hx,hsubset l hl hy⟩
  calc
    _ ≤ ∑ l ∈ L, (T l).card := Finset.sum_le_sum (fun l _ ↦ sq_sub_one_le_offDiag_card (A l))
    _ = _ := (Finset.card_biUnion hdis).symm
    _ ≤ (P ×ˢ P).card := Finset.card_le_card hTU
    _ = _ := by simp [sq]

/-- Every point assigned to a line in a cell, *after the first*, counts as a
surplus incidence. The square of the total surplus is controlled by the
number of nonempty cell-line pairs times the sum of squared cell sizes. -/
theorem open_surplus_sq_le (S : Finset κ) (L : Finset ι) (C : κ → Finset α)
    (A : κ → ι → Finset α) (hsub : ∀ i ∈ S, ∀ l ∈ L, A i l ⊆ C i)
    (hpair : ∀ i ∈ S, ∀ l ∈ L, ∀ l' ∈ L, ∀ x ∈ A i l, ∀ y ∈ A i l, x ≠ y →
      x ∈ A i l' → y ∈ A i l' → l = l') :
    let hit := (S ×ˢ L).filter fun il ↦ (A il.1 il.2).Nonempty
    (∑ il ∈ hit, ((A il.1 il.2).card-1))^2 ≤ hit.card * ∑ i ∈ S, (C i).card^2 := by
  classical
  dsimp only
  let H := (S ×ˢ L).filter fun il ↦ (A il.1 il.2).Nonempty
  let b (il : κ × ι) := (A il.1 il.2).card-1
  have hsq : ∑ il ∈ H, (b il)^2 ≤ ∑ i ∈ S, (C i).card ^ 2 := by
    calc
      _ ≤ ∑ il ∈ S ×ˢ L, (b il)^2 := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      _ = _ := Finset.sum_product ..
      _ ≤ _ := Finset.sum_le_sum fun i hi ↦ sum_line_surpluses_sq (C i) L (A i) (hsub i hi) (hpair i hi)
  exact (sq_sum_le_card_mul_sum_sq : (∑ il ∈ H, b il)^2 ≤ H.card * ∑ il ∈ H, (b il)^2).trans
    (Nat.mul_le_mul_left _ hsq)

/-- If each cell has at most `M/B` points, the ensemble has at most `M`
points, and each line hits at most `W` cells, then
`B * surplus² ≤ W * (#lines) * M²`. -/
theorem balanced_surplus_sq (S : Finset κ) (L : Finset ι) (C : κ → Finset α)
    (A : κ → ι → Finset α) (M B W : ℕ)
    (hC : ∑ i ∈ S, (C i).card ≤ M) (hbal : ∀ i ∈ S, B*(C i).card ≤ M)
    (hvis : ∀ l ∈ L, (S.filter (fun i ↦ (A i l).Nonempty)).card ≤ W)
    (hsub : ∀ i ∈ S, ∀ l ∈ L, A i l ⊆ C i)
    (hpair : ∀ i ∈ S, ∀ l ∈ L, ∀ l' ∈ L, ∀ x ∈ A i l, ∀ y ∈ A i l, x ≠ y →
      x ∈ A i l' → y ∈ A i l' → l = l') :
    let I := ∑ i ∈ S, ∑ l ∈ L, (A i l).card
    B*(I-W*L.card)^2 ≤ W*L.card*M^2 := by
  classical
  let H := (S ×ˢ L).filter fun il ↦ (A il.1 il.2).Nonempty
  have hH : H.card ≤ W*L.card := by
    calc
      _ = ∑ l ∈ L, (S.filter (fun i ↦ (A i l).Nonempty)).card := by
        simp_rw [H, Finset.card_filter, Finset.sum_product]; exact Finset.sum_comm
      _ ≤ ∑ _l ∈ L, W := Finset.sum_le_sum hvis
      _ = _ := by simp [Nat.mul_comm]
  let b (il : κ × ι) := (A il.1 il.2).card-1
  have hsum : (∑ il ∈ H, b il) + H.card = ∑ i ∈ S, ∑ l ∈ L, (A i l).card := by
    calc
      _ = ∑ il ∈ H, (b il + 1) := by simp [Finset.sum_add_distrib]
      _ = ∑ il ∈ H, (A il.1 il.2).card := by
        apply Finset.sum_congr rfl; intro il hi
        have hpos := (Finset.mem_filter.mp hi).2.card_pos
        dsimp [b]; omega
      _ = ∑ il ∈ S ×ˢ L, (A il.1 il.2).card := by
        apply Finset.sum_subset (Finset.filter_subset ..)
        intro il hil hn
        change il ∉ (S ×ˢ L).filter _ at hn
        simp_all [Finset.not_nonempty_iff_eq_empty]
      _ = _ := Finset.sum_product ..
  have hB : B * (∑ i ∈ S, (C i).card^2) ≤ M^2 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ S, M * (C i).card := Finset.sum_le_sum fun i hi ↦ by
        rw [sq, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (hbal i hi)
      _ = _ := (Finset.mul_sum ..).symm
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_left M hC
  have hsq := open_surplus_sq_le S L C A hsub hpair
  change (∑ il ∈ H, b il)^2 ≤ H.card * ∑ i ∈ S, (C i).card^2 at hsq
  dsimp only
  calc
    _ ≤ B * (∑ il ∈ H, b il)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ B * (H.card * ∑ i ∈ S, (C i).card^2) := Nat.mul_le_mul_left _ hsq
    _ = H.card * (B * ∑ i ∈ S, (C i).card^2) := by ring
    _ ≤ _ := Nat.mul_le_mul hH hB

end Erdos1083.CellIncidence
