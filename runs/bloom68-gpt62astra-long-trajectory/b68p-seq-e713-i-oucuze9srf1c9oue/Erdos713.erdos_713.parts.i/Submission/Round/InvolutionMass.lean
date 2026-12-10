import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic

/-! # Strictly more than three quarters of a finite group are involutive only at 2-power order

The square-to-one count includes the identity. Four translates of the good set
always intersect, yielding commutativity with every involution without assuming the
group abelian in advance. The strict inequality is important (consider the dihedral
group of order eight).
-/

namespace Detour713

open Finset

variable {K : Type*} [Group K] [Fintype K]

private theorem four_good (h : 3*Nat.card K < 4*Nat.card {x : K // x*x = 1})
    (f : Fin 4 → Equiv.Perm K) : ∃ y : K, ∀ j : Fin 4, f j y * f j y = 1 := by
  classical
  let I := univ.filter fun x : K ↦ x*x = 1
  let C (j : Fin 4) := Iᶜ.map (f j).symm.toEmbedding
  have hcards (j : Fin 4) : (C j).card = Fintype.card K - I.card := by simp only [C, card_map, card_compl]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  change 3*Fintype.card K < 4*I.card at h
  by_contra! hn
  have hsub : (univ : Finset K) ⊆ univ.biUnion C := by
    intro x _
    obtain ⟨j,hj⟩ := hn x
    apply mem_biUnion.mpr ⟨j,mem_univ _,?_⟩
    simpa only [C, mem_map_equiv, Equiv.symm_symm, mem_compl, I, mem_filter, mem_univ, true_and] using hj
  have hle := (card_le_card hsub).trans card_biUnion_le
  simp only [hcards, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hle
  have hI : I.card ≤ Fintype.card K := card_le_univ _
  omega

omit [Fintype K] in
private theorem commute_of_three_sq {a b : K} (ha : a*a = 1) (hb : b*b = 1)
    (hab : (a*b)*(a*b) = 1) : a*b = b*a := by
  calc
    _ = (a*b)⁻¹ := (inv_eq_of_mul_eq_one_right hab).symm
    _ = _ := by rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hb, inv_eq_of_mul_eq_one_right ha]

private theorem involution_central (h : 3*Nat.card K < 4*Nat.card {x : K // x*x = 1})
    (a z : K) (ha : a*a = 1) : a*z = z*a := by
  obtain ⟨b,hb⟩ := four_good h ![Equiv.refl K, Equiv.mulLeft a, Equiv.mulLeft z, Equiv.mulLeft (a*z)]
  have hb₀ : b*b = 1 := hb 0
  have h₁ := commute_of_three_sq ha hb₀ (show (a*b)*(a*b) = 1 from hb 1)
  have h₂ := commute_of_three_sq ha (show (z*b)*(z*b) = 1 from hb 2)
    (by simpa only [← mul_assoc a z b] using (show ((a*z)*b)*((a*z)*b) = 1 from hb 3))
  exact mul_right_cancel (calc
    a*z*b = a*(z*b) := mul_assoc ..
    _ = z*b*a := h₂
    _ = z*a*b := by rw [mul_assoc, ← h₁, ← mul_assoc])

/-- Including the identity, more than a `3/4` fraction squaring to one forces all
elements to square to one. -/
theorem square_one_of_three_quarters (h : 3*Nat.card K < 4*Nat.card {x : K // x*x = 1})
    (z : K) : z^2 = 1 := by
  obtain ⟨b,hb⟩ := four_good h ![Equiv.refl K, Equiv.mulLeft z, Equiv.refl K, Equiv.refl K]
  have h₁ : b*b = 1 := hb 0
  have h₂ : (z*b)*(z*b) = 1 := hb 1
  have hc : Commute (z*b) b := involution_central h (z*b) b h₂
  have hz : z*b*b = z := by rw [mul_assoc, h₁, mul_one]
  simpa only [hz, pow_two, h₁, h₂, one_mul] using hc.mul_pow 2

/-- Sharp strict-density criterion for 2-power cardinality; no group order
classification and no model of the group operation are assumed. -/
theorem card_power_two_of_three_quarters (h : 3*Nat.card K < 4*Nat.card {x : K // x*x = 1}) :
    ∃ r : ℕ, Nat.card K = 2^r := by
  apply IsPGroup.exists_card_eq
  intro z
  exact ⟨1, by simpa only [pow_one] using square_one_of_three_quarters h z⟩

end Detour713
