import FormalConjecturesUtil

/-! # A two-endpoint cover for reduced ratio heights -/

namespace Erdos126

private def ratioHeight (a b : ℕ) : ℕ := (a + b) / Nat.gcd a b

private theorem ratioHeight_parts (a b : ℕ) :
    ratioHeight a b = a / a.gcd b + b / a.gcd b :=
  Nat.add_div_of_dvd_right (Nat.gcd_dvd_left a b)

private theorem ratioHeight_comm (a b : ℕ) : ratioHeight a b = ratioHeight b a := by
  simp only [ratioHeight, Nat.add_comm a b, Nat.gcd_comm a b]

private theorem ratioHeight_scale {k : ℕ} (hk : 0 < k) (a b : ℕ) :
    ratioHeight (k * a) (k * b) = ratioHeight a b := by
  simp only [ratioHeight, ← Nat.mul_add, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hk]

/-- Multiply the reduced fractions for `x/y` and `y/z`. Reducing the product
can only decrease its numerator-plus-denominator. -/
private theorem ratioHeight_through (x y z : ℕ) (hy : 0 < y) :
    ratioHeight x z ≤ ratioHeight x y * ratioHeight y z := by
  let g := x.gcd y
  let h := y.gcd z
  let p := (x / g) * (y / h)
  let q := (y / g) * (z / h)
  have hp : (g * h) * p = y * x := by
    dsimp only [p, g, h]
    rw [Nat.mul_mul_mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left x y),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left y z), Nat.mul_comm]
  have hq : (g * h) * q = y * z := by
    dsimp only [q, g, h]
    rw [Nat.mul_mul_mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right x y),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right y z)]
  have hgh : 0 < g * h := Nat.mul_pos (Nat.gcd_pos_of_pos_right x hy)
    (Nat.gcd_pos_of_pos_left z hy)
  calc
    ratioHeight x z = ratioHeight (y * x) (y * z) := (ratioHeight_scale hy x z).symm
    _ = ratioHeight ((g * h) * p) ((g * h) * q) := by rw [hp, hq]
    _ = ratioHeight p q := ratioHeight_scale hgh p q
    _ ≤ p + q := Nat.div_le_self _ _
    _ ≤ ratioHeight x y * ratioHeight y z := by
      simp only [ratioHeight_parts, p, q, g, h, add_mul, mul_add]
      omega

/-- With the denominator `z` fixed and positive, the two reduced coordinates
uniquely determine the original numerator. -/
private theorem ratioParts_injective {z : ℕ} (hz : 0 < z) :
    Function.Injective (fun a : ℕ => (a / a.gcd z, z / a.gcd z)) := by
  intro a b hab
  obtain ⟨hp, hq⟩ := Prod.mk.inj hab
  have hg : a.gcd z = b.gcd z := by
    apply Nat.mul_left_cancel (Nat.div_gcd_pos_of_pos_right a hz)
    calc
      z / a.gcd z * a.gcd z = z := Nat.div_mul_cancel (Nat.gcd_dvd_right a z)
      _ = z / a.gcd z * b.gcd z := by rw [hq, Nat.div_mul_cancel (Nat.gcd_dvd_right b z)]
  calc
    a = a / a.gcd z * a.gcd z := (Nat.div_mul_cancel (Nat.gcd_dvd_left a z)).symm
    _ = b / b.gcd z * b.gcd z := by rw [hp, hg]
    _ = b := Nat.div_mul_cancel (Nat.gcd_dvd_left b z)

private theorem card_le_ratioHeight_sq (E : Finset ℕ) (hE : ∀ a ∈ E, 0 < a)
    {z H : ℕ} (hz : 0 < z) (hH : ∀ a ∈ E, ratioHeight a z ≤ H) : E.card ≤ H ^ 2 := by
  calc
    E.card ≤ (Finset.range H ×ˢ Finset.range H).card := by
      apply Finset.card_le_card_of_injOn (fun a : ℕ => (a / a.gcd z, z / a.gcd z))
      · intro a ha
        have hh := hH a ha
        rw [ratioHeight_parts] at hh
        have hp := Nat.div_gcd_pos_of_pos_left z (hE a ha)
        have hq := Nat.div_gcd_pos_of_pos_right a hz
        exact Finset.mk_mem_product (Finset.mem_range.mpr (by omega))
          (Finset.mem_range.mpr (by omega))
      · exact (ratioParts_injective hz).injOn
    _ = H ^ 2 := by simp [pow_two]

/-- A pair attaining the maximum height covers `E` by the squared heights
from its two endpoints. -/
theorem height_cover (E : Finset ℕ) (hE : ∀ b ∈ E, 0 < b) (hm : 257 ≤ E.card) :
    ∃ (H x z : ℕ), x ∈ E ∧ z ∈ E ∧ 16 ≤ H ∧
      (∀ b ∈ E, ∀ c ∈ E, (b+c) / Nat.gcd b c ≤ H) ∧
      (∀ y ∈ E, H ≤ ((x+y) / Nat.gcd x y)^2 ∨ H ≤ ((z+y) / Nat.gcd z y)^2) := by
  have hne : E.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨x, z⟩, hxz, hmax⟩ := Finset.exists_max_image (E ×ˢ E)
    (fun p => ratioHeight p.1 p.2) (hne.product hne)
  obtain ⟨hx, hz⟩ := Finset.mem_product.mp hxz
  have hbound (b : ℕ) (hb : b ∈ E) (c : ℕ) (hc : c ∈ E) :
      ratioHeight b c ≤ ratioHeight x z := hmax (b, c) (Finset.mk_mem_product hb hc)
  refine ⟨ratioHeight x z, x, z, hx, hz, ?_, hbound, ?_⟩
  · have hcard := card_le_ratioHeight_sq E hE (hE z hz) (fun a ha => hbound a ha z hz)
    by_contra! hsmall
    have := Nat.pow_le_pow_left hsmall.le 2
    omega
  · intro y hy
    have h := ratioHeight_through x y z (hE y hy)
    rw [ratioHeight_comm y z] at h
    rcases le_total (ratioHeight x y) (ratioHeight z y) with hle | hle
    · right
      rw [pow_two]
      exact h.trans (Nat.mul_le_mul_right _ hle)
    · left
      rw [pow_two]
      exact h.trans (Nat.mul_le_mul_left _ hle)

end Erdos126
