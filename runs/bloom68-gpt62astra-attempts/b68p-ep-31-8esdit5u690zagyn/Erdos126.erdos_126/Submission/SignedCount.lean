import Submission.Basic

namespace Erdos126Aux

/-- For an involution on tags, the excess of opposite-tag over equal-tag ordered
pairs off the diagonal is at most the size of the underlying finset. -/
theorem signed_level_bound {β : Type*} [DecidableEq β] (C : Finset ℕ) (tag : ℕ → β)
    (neg : β → β) (hn : Function.Involutive neg) :
    -(C.card : ℤ) ≤ ∑ xy ∈ C.offDiag, ((if tag xy.1 = tag xy.2 then (1 : ℤ) else 0) - (if tag xy.1 = neg (tag xy.2) then (1 : ℤ) else 0)) := by
  let c : β → ℤ := fun b => (C.filter fun x => tag x = b).card
  let D := C.image tag ∪ (C.image tag).image neg
  have htag : ∀ x ∈ C, tag x ∈ D := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem tag hx)
  have hneg : ∀ b ∈ D, neg b ∈ D := by
    intro b hb
    rcases Finset.mem_union.mp hb with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem neg h)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      rw [hn a]
      exact Finset.mem_union_left _ ha
  let w : ℕ × ℕ → ℤ := fun xy =>
    (if tag xy.1 = tag xy.2 then 1 else 0) - (if tag xy.1 = neg (tag xy.2) then 1 else 0)
  -- Group the full pair sum by the tag of the second coordinate.
  have hcount : (∑ xy ∈ C ×ˢ C, w xy) = ∑ b ∈ D, c b * (c b - c (neg b)) := by
    calc
      (∑ xy ∈ C ×ˢ C, w xy) = ∑ y ∈ C, (c (tag y) - c (neg (tag y))) := by
        rw [Finset.sum_product_right]
        simp only [w, Finset.sum_sub_distrib, Finset.sum_boole, c]
      _ = ∑ b ∈ D, c b * (c b - c (neg b)) := by
        simpa only [Finset.sum_const, nsmul_eq_mul, c] using
          (Finset.sum_fiberwise_of_maps_to' htag (fun b => c b - c (neg b))).symm
  -- Reindexing the square sum by `neg` makes the sum of the AM-GM bounds symmetric.
  have hsq : (∑ b ∈ D, c (neg b) ^ 2) = ∑ b ∈ D, c b ^ 2 :=
    Finset.sum_nbij' neg neg hneg hneg (fun b _ => hn b) (fun b _ => hn b) (fun _ _ => rfl)
  have ham := Finset.sum_le_sum (s := D) (fun b _ => two_mul_le_add_sq (c b) (c (neg b)))
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_add_distrib, hsq] at ham
  have htotal : 0 ≤ ∑ xy ∈ C ×ˢ C, w xy := by
    rw [hcount]
    simp_rw [mul_sub, ← sq, Finset.sum_sub_distrib]
    omega
  have hdiag : ∑ xy ∈ C.diag, w xy ≤ (C.card : ℤ) := by
    calc
      (∑ xy ∈ C.diag, w xy) ≤ ∑ _xy ∈ C.diag, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro xy _
        dsimp [w]
        split_ifs <;> decide
      _ = _ := by simp
  rw [← C.diag_union_offDiag, Finset.sum_union C.disjoint_diag_offDiag] at htotal
  change -(C.card : ℤ) ≤ ∑ xy ∈ C.offDiag, w xy
  omega

end Erdos126Aux
