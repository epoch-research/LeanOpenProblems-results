import Submission.GPY.BilinearLargeSieve

/-!
# Elementary mass bounds for primitive-character families

At each positive modulus there are at most `φ(q)` primitive characters.  The
weighted mass of all primitive characters up to `Q` is at most `Q²`, while
the weighted mass at modulus one is at most one.  These elementary bounds
let one isolate the principal character in Vaughan's Type-I estimates.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 1000000

namespace GPY.CharacterFamily

open GPY.BilinearLargeSieve GPY.PrimitiveCharacter

/-- The number of primitive characters is at most Euler's totient. -/
theorem primitiveSet_card_le_totient (q : ℕ) (hq : 0 < q) :
    (primitiveSet q).card ≤ q.totient := by
  letI : NeZero q := ⟨hq.ne'⟩
  calc
    _ ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ _
    _ = q.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

theorem weight_nonneg (qc : Σ q : ℕ, DirichletCharacter ℂ q) : 0 ≤ weight qc := by
  unfold weight
  positivity

/-- The weighted mass at a fixed positive modulus is at most the modulus. -/
theorem fixed_modulus_weight_le (q : ℕ) (hq : 0 < q) :
    (∑ χ ∈ primitiveSet q, ((q : ℝ) / (q.totient : ℝ))) ≤ (q : ℝ) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hcard : ((primitiveSet q).card : ℝ) ≤ q.totient := by
    exact_mod_cast primitiveSet_card_le_totient q hq
  calc
    _ = ((primitiveSet q).card : ℝ) * ((q : ℝ) / (q.totient : ℝ)) := by simp
    _ ≤ (q.totient : ℝ) * ((q : ℝ) / (q.totient : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (div_nonneg (Nat.cast_nonneg q) hφ.le)
    _ = (q : ℝ) := by field_simp

/-- Total weighted primitive-character mass through `Q`. -/
theorem family_weight_le_sq (Q : ℕ) :
    (∑ qc ∈ family Q, weight qc) ≤ (Q : ℝ) ^ 2 := by
  classical
  unfold family
  rw [Finset.sum_sigma]
  have hpoint (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
      (∑ χ ∈ primitiveSet q, weight ⟨q, χ⟩) ≤ (Q : ℝ) := by
    have hq' := Finset.mem_Icc.mp hq
    have h := fixed_modulus_weight_le q (by omega)
    change (∑ χ ∈ primitiveSet q, weight ⟨q, χ⟩) ≤ (q : ℝ) at h
    exact h.trans (by exact_mod_cast hq'.2)
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, (Q : ℝ) := Finset.sum_le_sum hpoint
    _ = _ := by simp [pow_two]

/-- The weighted mass of the modulus-one part is at most one. -/
theorem family_weight_modulus_one_le (Q : ℕ) :
    (∑ qc ∈ family Q, if qc.1 = 1 then weight qc else 0) ≤ 1 := by
  classical
  unfold family
  rw [Finset.sum_sigma]
  have hsum : (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ primitiveSet q,
      if (⟨q, χ⟩ : Σ q : ℕ, DirichletCharacter ℂ q).1 = 1 then weight ⟨q, χ⟩ else 0) =
      ∑ q ∈ Finset.Icc 1 Q, if q = 1 then
        (∑ χ ∈ primitiveSet q, weight ⟨q, χ⟩) else 0 := by
    apply Finset.sum_congr rfl
    intro q hq
    by_cases h : q = 1 <;> simp [h]
  rw [hsum, Finset.sum_ite_eq']
  split_ifs with h
  · simpa only [weight, Nat.cast_one] using fixed_modulus_weight_le 1 (by norm_num)
  · norm_num

/-- Bounding the modulus-one contribution separately and using total mass
for all other moduli. -/
theorem family_two_bounds (Q : ℕ) (F : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hone : ∀ qc ∈ family Q, qc.1 = 1 → F qc ≤ A)
    (hrest : ∀ qc ∈ family Q, qc.1 ≠ 1 → F qc ≤ B) :
    (∑ qc ∈ family Q, weight qc * F qc) ≤ A + (Q : ℝ) ^ 2 * B := by
  classical
  have hpoint (qc : Σ q : ℕ, DirichletCharacter ℂ q) (hqc : qc ∈ family Q) :
      weight qc * F qc ≤ (if qc.1 = 1 then weight qc * A else 0) + weight qc * B := by
    have hw := weight_nonneg qc
    by_cases hq : qc.1 = 1
    · have h := mul_le_mul_of_nonneg_left (hone qc hqc hq) hw
      simp only [if_pos hq]
      nlinarith
    · have h := mul_le_mul_of_nonneg_left (hrest qc hqc hq) hw
      simpa [hq] using h
  have hfactor : (∑ qc ∈ family Q, if qc.1 = 1 then weight qc * A else 0) =
      (∑ qc ∈ family Q, if qc.1 = 1 then weight qc else 0) * A := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro qc hqc
    split_ifs <;> simp
  calc
    _ ≤ ∑ qc ∈ family Q, ((if qc.1 = 1 then weight qc * A else 0) + weight qc * B) :=
      Finset.sum_le_sum hpoint
    _ = (∑ qc ∈ family Q, if qc.1 = 1 then weight qc else 0) * A +
        (∑ qc ∈ family Q, weight qc) * B := by rw [Finset.sum_add_distrib, hfactor, ← Finset.sum_mul]
    _ ≤ 1 * A + (Q : ℝ) ^ 2 * B :=
      add_le_add (mul_le_mul_of_nonneg_right (family_weight_modulus_one_le Q) hA)
        (mul_le_mul_of_nonneg_right (family_weight_le_sq Q) hB)
    _ = _ := by ring

#print axioms primitiveSet_card_le_totient
#print axioms fixed_modulus_weight_le
#print axioms family_weight_le_sq
#print axioms family_weight_modulus_one_le
#print axioms family_two_bounds

end GPY.CharacterFamily
