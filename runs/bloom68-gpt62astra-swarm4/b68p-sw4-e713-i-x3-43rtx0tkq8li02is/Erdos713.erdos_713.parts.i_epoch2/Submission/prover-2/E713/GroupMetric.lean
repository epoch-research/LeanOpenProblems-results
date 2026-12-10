import Submission.E713.LatinDefs

/-! Bi-invariance and the triangle inequality for normalized permutation Hamming distance. -/

open Finset
open scoped Classical
namespace E713.Latin
noncomputable section

variable {X : Type*} [Fintype X]

@[simp] theorem dh_self (a : Equiv.Perm X) : dh a a = 0 := by simp [dh]

theorem dh_comm (a b : Equiv.Perm X) : dh a b = dh b a := by simp [dh, ne_comm]

theorem dh_triangle (a b c : Equiv.Perm X) : dh a c ≤ dh a b + dh b c := by
  let bad (u v : Equiv.Perm X) := univ.filter fun x => u x ≠ v x
  have h : bad a c ⊆ bad a b ∪ bad b c := by
    intro x hx
    simp only [bad, mem_union, mem_filter, mem_univ, true_and] at *
    by_cases h : a x = b x
    · exact Or.inr (fun h' => hx (h.trans h'))
    · exact Or.inl h
  have hc := (card_le_card h).trans (card_union_le _ _)
  unfold dh
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hc

@[simp] theorem dh_mul_left (c a b : Equiv.Perm X) : dh (c*a) (c*b) = dh a b := by
  simp [dh, Equiv.Perm.mul_apply]

@[simp] theorem dh_mul_right (a b c : Equiv.Perm X) : dh (a*c) (b*c) = dh a b := by
  unfold dh
  congr 2
  apply Finset.card_equiv c
  intro i
  constructor
  · intro h; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
  · intro h; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩

theorem dh_mul_le (a b c d : Equiv.Perm X) : dh (a*b) (c*d) ≤ dh a c + dh b d := by
  simpa using dh_triangle (a*b) (c*b) (c*d)

theorem dh_inv_left (a b c : Equiv.Perm X) : dh (a⁻¹ * b) c = dh b (a * c) := by
  simpa using (dh_mul_left a (a⁻¹*b) c).symm

theorem dh_inv_right (a b c : Equiv.Perm X) : dh (a*b⁻¹) c = dh a (c*b) := by
  simpa using (dh_mul_right (a*b⁻¹) c b).symm

@[simp] theorem dh_inv_inv (a b : Equiv.Perm X) : dh a⁻¹ b⁻¹ = dh a b := by
  calc
    dh a⁻¹ b⁻¹ = dh 1 (a * b⁻¹) := by simpa using (dh_mul_left a a⁻¹ b⁻¹).symm
    _ = dh b a := by simpa using (dh_mul_right 1 (a*b⁻¹) b).symm
    _ = _ := dh_comm _ _

end
end E713.Latin
