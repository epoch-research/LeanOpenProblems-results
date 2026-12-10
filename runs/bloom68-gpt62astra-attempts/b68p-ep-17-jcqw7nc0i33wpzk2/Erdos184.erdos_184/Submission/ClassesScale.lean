import Mathlib

/-!
# Scale estimates for the class extraction

All estimates are integral. `floor_cover` absorbs any loss due to rounding the
degree and the greedy stopping threshold. The `p^10000` assumption will in
particular supply `p^7 ≤ m`, all that is needed in this part of the reduction.
-/

namespace EG184.Classes

/-- When the quotient is nonzero it loses at most a factor of two. -/
theorem floor_cover {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) : m ≤ 2 * k * (m / k) := by
  have hpos := Nat.div_pos hkm hk
  calc
    m ≤ k * (m / k + 1) := (Nat.lt_mul_div_succ m hk).le
    _ ≤ k * (2 * (m / k)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl

private theorem degree_cover {p m : ℕ} (hp : 2 ≤ p) (hm : p^7 ≤ m) :
    m ≤ (4*p) * (m / (2*p)) := by
  have hp0 : 0 < p := by omega
  have h2 : 2*p ≤ m := calc
    _ ≤ p * p := Nat.mul_le_mul_right _ hp
    _ = p^2 := (pow_two p).symm
    _ ≤ p^7 := Nat.pow_le_pow_right hp0 (by decide)
    _ ≤ _ := hm
  simpa only [← Nat.mul_assoc, Nat.reduceMul] using floor_cover (k := 2*p) (by positivity) h2

/-- The total low-pair charge fits in half the squared first-moment budget. -/
theorem codegree_budget {p m s : ℕ} (hp : 100000 ≤ p) (hm : p^7 ≤ m) (hs : s ≤ m) :
    2000 * s * (m / p^3) ≤ (m / (2*p))^2 := by
  have hp0 : 0 < p := by omega
  have hd := degree_cover (by omega : 2 ≤ p) hm
  let q := m / p^3
  apply Nat.le_of_mul_le_mul_right (c := (4*p)^2) _ (by positivity)
  calc
    (2000 * s * q) * (4*p)^2 = s * q * p^2 * 32000 := by ring
    _ ≤ m * q * p^2 * p := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs))
      (by omega)
    _ = m * (q * p^3) := by ring
    _ ≤ m^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    _ ≤ ((4*p) * (m / (2*p)))^2 := Nat.pow_le_pow_left hd 2
    _ = _ := by rw [mul_pow, Nat.mul_comm ((4*p)^2)]

/-- A large enough remainder and a favorable center leave room both for the
endpoint exclusions in `trim` and for a class of size at least `m / p^7`. -/
theorem neighborhood_size {p m s y a : ℕ} (hp : 100000 ≤ p) (hm : p^7 ≤ m) (hs : s ≤ m)
    (hy : m / p^5 ≤ y) (ha : m / (2*p) * y ≤ 2 * s * a) :
    40 ≤ a ∧ ∀ u : ℕ, a ≤ 2 * u → m ≤ p^7 * u := by
  have hp0 : 0 < p := by omega
  have hd := degree_cover (by omega : 2 ≤ p) hm
  have h5 : p^5 ≤ m := (Nat.pow_le_pow_right hp0 (by decide : 5 ≤ 7)).trans hm
  have hy' : m ≤ (2*p^5) * y := (floor_cover (pow_pos hp0 5) h5).trans (Nat.mul_le_mul_left _ hy)
  have hya : y ≤ 8*p*a := by
    apply Nat.le_of_mul_le_mul_left (c := m) _ ((pow_pos hp0 7).trans_le hm)
    calc
      m * y ≤ ((4*p) * (m / (2*p))) * y := Nat.mul_le_mul_right _ hd
      _ = (4*p) * ((m / (2*p)) * y) := Nat.mul_assoc ..
      _ ≤ (4*p) * (2 * s * a) := Nat.mul_le_mul_left _ ha
      _ ≤ (4*p) * (2 * m * a) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs))
      _ = _ := by ring
  have hb : m ≤ 16*p^6*a := calc
    _ ≤ (2*p^5) * y := hy'
    _ ≤ (2*p^5) * (8*p*a) := Nat.mul_le_mul_left _ hya
    _ = _ := by ring
  have hpSmall : p ≤ 16*a := by
    apply Nat.le_of_mul_le_mul_left (c := p^6) _ (pow_pos hp0 6)
    calc
      p^6 * p = p^7 := (pow_succ p 6).symm
      _ ≤ 16*p^6*a := hm.trans hb
      _ = _ := by ac_rfl
  refine ⟨by omega, ?_⟩
  intro u hu
  calc
    m ≤ 16*p^6*a := hb
    _ ≤ 16*p^6*(2*u) := Nat.mul_le_mul_left _ hu
    _ = (p^6 * 32) * u := by ring
    _ ≤ (p^6 * p) * u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by rw [pow_succ p 6]

end EG184.Classes
