import FormalConjecturesUtil

/-! A single signed residue-class layer: equal-class pairs outnumber antipodal pairs
when diagonal pairs are included. -/

namespace E126

open Finset

/-- For any involution on a set of labels, deleting diagonal pairs from its signed
collision count loses at most the number of points. -/
theorem level_offdiag {α β : Type*} [DecidableEq α] [DecidableEq β] (B : Finset α)
    (g : α → β) (t : β → β) (ht : Function.Involutive t) :
    -(B.card : ℝ) ≤ ∑ z ∈ B.offDiag, ((if g z.1 = g z.2 then (1:ℝ) else 0) -
      (if g z.1 = t (g z.2) then 1 else 0)) := by
  classical
  let C := (B.image g) ∪ (B.image g).image t
  let m (b : β) : ℝ := (B.filter fun x ↦ g x = b).card
  have hC (x : α) (hx : x ∈ B) : g x ∈ C := mem_union_left _ (mem_image_of_mem g hx)
  have hTC : C.image t = C := by
    dsimp only [C]
    rw [image_union]
    have htt : t ∘ t = id := funext ht
    have htwo : ((B.image g).image t).image t = B.image g := by
      rw [image_image, htt, image_id]
    rw [htwo, union_comm]
  have eval_pair (u : β → β) :
      (∑ z ∈ B ×ˢ B, (if g z.1 = u (g z.2) then (1:ℝ) else 0)) =
      ∑ b ∈ C, m b * m (u b) := by
    rw [sum_product, sum_comm]
    have hinner (y : α) : (∑ x ∈ B, (if g x = u (g y) then (1:ℝ) else 0)) =
        m (u (g y)) := by
      simp [m]
    simp only [hinner]
    rw [← sum_fiberwise_of_maps_to hC (fun y ↦ m (u (g y)))]
    apply sum_congr rfl
    intro b hb
    calc
      _ = (B.filter fun x ↦ g x = b).card • m (u b) :=
        sum_eq_card_nsmul fun x hx ↦ by rw [(mem_filter.mp hx).2]
      _ = _ := by simp [m, nsmul_eq_mul]
  have hsq : (∑ b ∈ C, m (t b)^2) = ∑ b ∈ C, m b ^ 2 := by
    calc
      _ = ∑ b ∈ C.image t, m b^2 :=
        (sum_image ht.injective.injOn).symm
      _ = _ := by rw [hTC]
  have hnn : (0:ℝ) ≤ ∑ b ∈ C, (m b - m (t b))^2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, hsq] at hnn
  let F (z : α × α) : ℝ := (if g z.1 = g z.2 then (1:ℝ) else 0) -
    (if g z.1 = t (g z.2) then 1 else 0)
  have hsum : (0:ℝ) ≤ ∑ z ∈ B ×ˢ B, F z := by
    simp only [F, sum_sub_distrib]
    have he := eval_pair id
    simp only [id_eq] at he
    rw [he, eval_pair t]
    simpa [sq] using (show (0:ℝ) ≤ ∑ b ∈ C, m b ^2 - ∑ b ∈ C, m b * m (t b) by linarith)
  have hdiag : ∑ z ∈ B.diag, F z ≤ B.card := by
    rw [sum_diag]
    calc
      _ ≤ ∑ _ ∈ B, (1:ℝ) := by
        apply sum_le_sum; intro x hx
        dsimp [F]; split_ifs <;> norm_num
      _ = _ := by simp
  rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag B)] at hsum
  change -(B.card : ℝ) ≤ ∑ z ∈ B.offDiag, F z
  linarith

end E126
