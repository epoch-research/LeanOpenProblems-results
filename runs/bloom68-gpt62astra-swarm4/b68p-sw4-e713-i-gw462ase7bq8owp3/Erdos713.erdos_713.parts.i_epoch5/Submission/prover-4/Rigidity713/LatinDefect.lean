import Submission.Rigidity713.LatinCounts

/-! # Relative involutions from the rectangle rule

For *each fixed pair* of columns the two cross-symbol maps are permutations.
Thus the Hamming error in applying the rectangle rule costs at most twice the
combined hole count of the two columns, without any independence assumption.
-/

open Finset Fintype
open scoped Classical
namespace Rigidity713.Latin

variable {V : Type*} [Fintype V]

/-- Relative-involution defect, written with a common right factor cancelled. -/
noncomputable def relErr (p q : Equiv.Perm V) := ham (p * q⁻¹) (q * p⁻¹)

theorem square_rel (p q : Equiv.Perm V) : ham ((p * q⁻¹)^2) 1 = relErr p q := by
  calc
    _ = ham ((p * q⁻¹) * (p * q⁻¹)) ((q * p⁻¹) * (p * q⁻¹)) := by
      rw [pow_two]; congr 1; group
    _ = _ := ham_mul_right _ _ _

theorem rel_cross (p q : Equiv.Perm V) : relErr p q = ham (p⁻¹ * q) (q⁻¹ * p) := by
  calc
    _ = ham (q * p⁻¹) (p * q⁻¹) := ham_flip _ _
    _ = ham ((p * (p⁻¹ * q)) * p⁻¹) ((p * (q⁻¹ * p)) * p⁻¹) := by congr 1 <;> group
    _ = _ := by rw [ham_mul_right, ham_mul_left]

theorem rel_common_right (p q c : Equiv.Perm V) : relErr (p*c) (q*c) = relErr p q := by
  unfold relErr
  congr 1 <;> group

variable {f : V → Equiv.Perm V} {present : V → V → Prop}

/-- Four possibly absent cells suffice to explain any error at `z`. -/
theorem rect_bound (h : NearLatin f present) (i j : V) :
    relErr (f i) (f j) ≤ 2 * (missing present i + missing present j) := by
  let p := (f i)⁻¹ * f j
  let q := (f j)⁻¹ * f i
  have pt (z : V) : diff (p z) (q z) ≤ bit (¬present i z) +
      (bit (¬present j z) + (bit (¬present i (p z)) + bit (¬present j (q z)))) := by
    apply guard_bit (diff_le_one _ _)
    intro hi
    apply guard_bit (diff_le_one _ _)
    intro hj
    apply guard_bit (diff_le_one _ _)
    intro hp
    apply (Nat.add_zero _ ▸ guard_bit (P := present j (q z)) (c := 0) (diff_le_one _ _) ?_)
    intro hq
    have he : p z = q z := h.rectangle i j z hi hj hp hq
    simp [he]
  rw [rel_cross, ham_as_sum]
  calc
    _ ≤ _ := sum_le_sum (fun z _ => pt z)
    _ = _ := by
      simp only [sum_add_distrib, Equiv.sum_comp p (fun z => bit (¬present i z)),
        Equiv.sum_comp q (fun z => bit (¬present j z)), missing]
      omega

theorem sep_bound (h : NearLatin f present) {i j : V} (hij : i ≠ j) :
    card V ≤ ham (f i) (f j) + missing present i + missing present j := by
  have pt (z : V) : 1 ≤ bit (¬present i z) + (bit (¬present j z) + diff (f i z) (f j z)) := by
    apply guard_bit (le_refl _)
    intro hi
    apply guard_bit (le_refl _)
    intro hj
    have he := mt (h.latin i j z hi hj) hij
    simp [diff, bit, he]
  calc
    _ = ∑ _z : V, 1 := by simp
    _ ≤ _ := sum_le_sum (fun z _ => pt z)
    _ = _ := by simp only [sum_add_distrib, missing, ← ham_as_sum]; omega

/-- Change the common symbol coordinates so that the base column becomes `1`. -/
noncomputable def normalized (f : V → Equiv.Perm V) (k i : V) : Equiv.Perm V :=
  f i * (f k)⁻¹

theorem normalized_rel (h : NearLatin f present) (k i j : V) :
    relErr (normalized f k i) (normalized f k j) ≤ 2 * (missing present i + missing present j) :=
  (rel_common_right ..).le.trans (rect_bound h i j)

theorem normalized_comm (h : NearLatin f present) (k i j : V) :
    let u := normalized f k
    ham (u i * u j) (u j * u i) ≤ 4 * (missing present i + missing present j + missing present k) := by
  let u := normalized f k
  have hk : u k = 1 := by simp [u, normalized]
  have inv (a : V) : ham (u a) (u a)⁻¹ ≤ 2 * (missing present a + missing present k) := by
    have hr : relErr (u a) (u k) ≤ _ := normalized_rel h k a k
    simpa [hk, relErr] using hr
  have hr : ham (u i * (u j)⁻¹) (u j * (u i)⁻¹) ≤ _ := normalized_rel h k i j
  have h₁ := ham_triangle (u i * u j) (u i * (u j)⁻¹) (u j * u i)
  have h₂ := ham_triangle (u i * (u j)⁻¹) (u j * (u i)⁻¹) (u j * u i)
  rw [ham_mul_left] at h₁
  rw [ham_mul_left, ham_flip (u i)⁻¹ (u i)] at h₂
  have := inv i
  have := inv j
  change ham (u i * u j) (u j * u i) ≤ _
  omega

end Rigidity713.Latin
