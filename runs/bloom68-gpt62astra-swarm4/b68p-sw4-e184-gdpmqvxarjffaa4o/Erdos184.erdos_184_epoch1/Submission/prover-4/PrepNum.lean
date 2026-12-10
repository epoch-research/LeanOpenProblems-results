import FormalConjecturesUtil

/-! # Arithmetic bounds for boundary preparation -/

namespace EG184.Prep

theorem radius_pos {k t : ℕ} (ht : 100 ≤ t) (hk : t ^ 80 ≤ k) : 0 < k / t ^ 24 := by
  have hp : 0 < t := by omega
  exact Nat.div_pos ((Nat.pow_le_pow_right hp (by decide : 24 ≤ 80)).trans hk) (pow_pos hp _)

/-- Two additional powers of `t` absorb a factor `c * t` when `c ≤ t`. -/
private theorem absorb {c t i j : ℕ} (ht : 0 < t) (hc : c ≤ t) (hij : i + 2 ≤ j) :
    c * t * t ^ i ≤ t ^ j := calc
  _ ≤ t * t * t ^ i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  _ = t ^ (i + 2) := by rw [pow_add, pow_two]; ac_rfl
  _ ≤ _ := Nat.pow_le_pow_right ht hij

/-- The fee, the two removed populations, and the rounded radius all fit in the budget. -/
theorem prep_budget (t k m fees z y : ℕ) (ht : 100 ≤ t) (hk : t ^ 80 ≤ k)
    (hm : t ^ 80 * m ≤ k ^ 2) (hfee : fees * (k / t ^ 64 + 1) ≤ m)
    (hz : z * (k / t ^ 24) ≤ (k / t ^ 64 + 2) * k) (hy : y * k ≤ t ^ 20 * m) :
    0 < k / t ^ 24 ∧ fees ≤ k ∧ z ≤ k ∧ 4 * t * (z + y) ≤ k ∧
      2 * (k / t ^ 24) * t ^ 24 ≤ 2 * k := by
  let L := k / t ^ 64
  have hp : 0 < t := by omega
  have hk0 : 0 < k := (pow_pos hp 80).trans_le hk
  have h64 : t ^ 64 ≤ t ^ 80 := Nat.pow_le_pow_right hp (by decide)
  have hL : 0 < L := Nat.div_pos (h64.trans hk) (pow_pos hp _)
  have pay {n : ℕ} (h : n * k ≤ t ^ 80 * m) : n ≤ k :=
    Nat.le_of_mul_le_mul_right ((h.trans hm).trans_eq (pow_two k)) hk0
  have hf : fees ≤ k := pay <| calc
    fees * k ≤ fees * (t ^ 64 * (L + 1)) :=
      Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ k (pow_pos hp 64)).le
    _ = t ^ 64 * (fees * (L + 1)) := mul_left_comm ..
    _ ≤ t ^ 80 * m := Nat.mul_le_mul h64 hfee
  have hy8 : 8 * t * y ≤ k := pay <| calc
    8 * t * y * k = (8 * t) * (y * k) := Nat.mul_assoc ..
    _ ≤ (8 * t) * (t ^ 20 * m) := Nat.mul_le_mul_left _ hy
    _ = (8 * t * t ^ 20) * m := (Nat.mul_assoc ..).symm
    _ ≤ t ^ 80 * m := Nat.mul_le_mul_right _ (absorb hp (by omega) (by decide))
  -- Compare the two quotients before cancelling `L + 2` in the bound on `z`.
  have hgap : (L + 2) * (8 * t) ≤ k / t ^ 24 := by
    apply (Nat.le_div_iff_mul_le (pow_pos hp 24)).2
    calc
      (L + 2) * (8 * t) * t ^ 24 ≤ (3 * L) * (8 * t) * t ^ 24 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = L * (24 * t * t ^ 24) := by ring
      _ ≤ L * t ^ 64 := Nat.mul_le_mul_left _ (absorb hp (by omega) (by decide))
      _ ≤ k := Nat.div_mul_le_self ..
  have hz8 : 8 * t * z ≤ k := by
    apply Nat.le_of_mul_le_mul_left (c := L + 2) ?_ (by omega)
    calc
      (L + 2) * (8 * t * z) = z * ((L + 2) * (8 * t)) := by ac_rfl
      _ ≤ z * (k / t ^ 24) := Nat.mul_le_mul_left _ hgap
      _ ≤ (L + 2) * k := hz
  refine ⟨radius_pos ht hk, hf, (Nat.le_mul_of_pos_left z (by omega : 0 < 8 * t)).trans hz8, ?_, ?_⟩
  · simp only [Nat.mul_add, Nat.mul_assoc] at hz8 hy8 ⊢
    omega
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

end EG184.Prep
