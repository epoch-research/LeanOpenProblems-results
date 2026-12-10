import Submission.ESBase

/-! Coupling two constant-height layers. Off-diagonal pairs inside the intersection
receive an extra reciprocal weight, so forbidding equal real labels costs at most one
unit in the whole rectangle without violating either set of extension caps. -/

namespace ES

section
variable {V : Type} [DecidableEq V]

/-- Start with unit weights on the off-diagonal rectangle. Only the common
square needs a correction: its off-diagonal entries get an extra `1 / |S ∩ R|`. -/
private def uniformEntry (S R : Finset V) (x y : V) : ℚ :=
  (if x ∈ S ∧ y ∈ R.erase x then 1 else 0) +
    (if x ∈ S ∩ R ∧ y ∈ (S ∩ R).erase x then ((S ∩ R).card : ℚ)⁻¹ else 0)

private theorem uniformEntry_diag (S R : Finset V) (x : V) : uniformEntry S R x x = 0 := by
  simp [uniformEntry]

private theorem uniformEntry_swap (S R : Finset V) (x y : V) :
    uniformEntry S R x y = uniformEntry R S y x := by
  simp only [uniformEntry, Finset.mem_erase, Finset.inter_comm, and_assoc, and_left_comm,
    and_comm, ne_comm]

variable [Fintype V]

private theorem sum_on_finset (T : Finset V) (a : ℚ) :
    (∑ y, if y ∈ T then a else 0) = (T.card : ℚ) * a := by
  simp [nsmul_eq_mul]

/-- A common row loses the reciprocal of the intersection size, and every
other row has its full uncorrected mass. -/
private theorem uniformEntry_sum (S R : Finset V) (x : V) :
    ∑ y, uniformEntry S R x y = (if x ∈ S then (R.card : ℚ) else 0) -
      (if x ∈ S ∩ R then ((S ∩ R).card : ℚ)⁻¹ else 0) := by
  by_cases hx : x ∈ S
  · by_cases hr : x ∈ R
    · have hi : x ∈ S ∩ R := Finset.mem_inter.mpr ⟨hx, hr⟩
      have hn : ((S ∩ R).card : ℚ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero_of_mem hi
      simp only [uniformEntry, hx, hi, true_and, if_true, Finset.sum_add_distrib,
        sum_on_finset, mul_one, Finset.cast_card_erase_of_mem hr, Finset.cast_card_erase_of_mem hi]
      rw [sub_mul, mul_inv_cancel₀ hn, one_mul]
      ring
    · have hi : x ∉ S ∩ R := fun h ↦ hr (Finset.mem_inter.mp h).2
      simp only [uniformEntry, hx, hi, true_and, false_and, if_true, if_false, add_zero, sub_zero,
        Finset.erase_eq_of_notMem hr, sum_on_finset, mul_one]
  · simp [uniformEntry, hx]

private theorem uniformEntry_cap (S R : Finset V) (x : V) :
    Cap (if x ∈ S then (R.card : ℚ) + 1 else 0) (uniformEntry S R x) := by
  have h (y : V) : (∑ z, uniformEntry S R x z) + uniformEntry S R x y ≤
      if x ∈ S then (R.card : ℚ) + 1 else 0 := by
    rw [uniformEntry_sum]
    by_cases hx : x ∈ S
    · have hb : 0 ≤ ((S ∩ R).card : ℚ)⁻¹ := by positivity
      by_cases hi : x ∈ S ∩ R
      · simp only [uniformEntry, hx, hi, true_and, if_true]
        split_ifs <;> linarith
      · simp only [uniformEntry, hx, hi, true_and, false_and, if_true, if_false, add_zero, sub_zero]
        split_ifs <;> linarith
    · simp [uniformEntry, hx]
  refine ⟨?_, ?_, h⟩
  · intro y
    unfold uniformEntry
    split_ifs <;> positivity
  · simpa only [uniformEntry_diag, add_zero] using h x

end

theorem uniformCell {V : Type} [Fintype V] [DecidableEq V] (S R : Finset V) :
    ∃ j : V → V → ℚ, (∀ x, Cap (if x ∈ S then (R.card : ℚ)+1 else 0) (j x)) ∧
      (∀ y, Cap (if y ∈ R then (S.card : ℚ)+1 else 0) (fun x ↦ j x y)) ∧
      (∀ x, j x x = 0) ∧ (S.card : ℚ)*R.card - 1 ≤ ∑ x, ∑ y, j x y := by
  refine ⟨uniformEntry S R, uniformEntry_cap S R, ?_, uniformEntry_diag S R, ?_⟩
  · intro y
    have e : (fun x ↦ uniformEntry S R x y) = uniformEntry R S y :=
      funext fun x ↦ uniformEntry_swap S R x y
    rw [e]
    exact uniformEntry_cap R S y
  · simp only [uniformEntry_sum, Finset.sum_sub_distrib, sum_on_finset]
    exact sub_le_sub_left mul_inv_le_one _

end ES
