import FormalConjecturesUtil

/-! # Heights of ratios of positive integers -/

namespace E126

open Finset

private def height (x y : ℕ) : ℕ := max x y / x.gcd y

private theorem height_comm (x y : ℕ) : height x y = height y x := by
  rw [height, max_comm, Nat.gcd_comm, height]

private theorem reduced_le_height (x y : ℕ) :
    x / x.gcd y ≤ height x y ∧ y / x.gcd y ≤ height x y :=
  ⟨Nat.div_le_div_right (le_max_left x y), Nat.div_le_div_right (le_max_right x y)⟩

private theorem gcd_dvd_max (x y : ℕ) : x.gcd y ∣ max x y := by
  rcases le_total x y with h | h
  · simpa only [max_eq_right h] using Nat.gcd_dvd_right x y
  · simpa only [max_eq_left h] using Nat.gcd_dvd_left x y

/-- When composing the ratios `x/y` and `y/z`, the product of their gcds is a
common divisor of `x*y` and `z*y`. Reducing by the full gcd can only lower the height. -/
private theorem height_triangle {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) :
    height x z ≤ height x y * height y z := by
  have hd : x.gcd y * y.gcd z ∣ x.gcd z * y := by
    rw [← Nat.gcd_mul_right x y z]
    apply Nat.dvd_gcd
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_left y z)
    · rw [mul_comm z y]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_right y z)
  have hn : max x z * y ≤ max x y * max y z := by
    rw [← max_mul_mul_right x z y, mul_comm z y]
    exact max_le (Nat.mul_le_mul (le_max_left x y) (le_max_left y z))
      (Nat.mul_le_mul (le_max_right x y) (le_max_right y z))
  calc
    height x z = max x z * y / (x.gcd z * y) := (Nat.mul_div_mul_right _ _ hy).symm
    _ ≤ (max x y * max y z) / (x.gcd y * y.gcd z) :=
      Nat.div_le_div hn (Nat.le_of_dvd (mul_pos (Nat.gcd_pos_of_pos_left z hx) hy) hd)
        (mul_ne_zero (Nat.gcd_pos_of_pos_right x hy).ne' (Nat.gcd_pos_of_pos_left z hy).ne')
    _ = height x y * height y z := Nat.mul_div_mul_comm (gcd_dvd_max x y) (gcd_dvd_max y z)

/-- Relative to `a > 0`, the reduced numerator and denominator determine `y`:
from the denominator one can recover `gcd y a`, then multiply by the numerator. -/
private theorem card_le_of_height_lt (A : Finset ℕ) {a k : ℕ} (ha : 0 < a)
    (hk : ∀ y ∈ A, height y a < k) : A.card ≤ k * k := by
  let f (y : ℕ) := (y / y.gcd a, a / y.gcd a)
  have hinv : Function.LeftInverse (fun p : ℕ × ℕ ↦ p.1 * (a / p.2)) f := by
    intro y
    change y / y.gcd a * (a / (a / y.gcd a)) = y
    rw [Nat.div_div_self (Nat.gcd_dvd_right y a) ha.ne', Nat.div_mul_cancel (Nat.gcd_dvd_left y a)]
  calc
    A.card ≤ (range k ×ˢ range k).card := by
      refine card_le_card_of_injOn f ?_ hinv.injective.injOn
      intro y hy
      obtain ⟨hl, hr⟩ := reduced_le_height y a
      exact mem_product.mpr ⟨mem_range.mpr (hl.trans_lt (hk y hy)),
        mem_range.mpr (hr.trans_lt (hk y hy))⟩
    _ = k * k := by simp

/-- A pair of maximal height bounds every reduced sum and supplies two anchors,
unless all heights are small enough that the set has at most 256 elements. -/
theorem anchors (A : Finset ℕ) (hpos : ∀ x ∈ A, 0 < x) :
    A.card ≤ 256 ∨ ∃ H a b : ℕ, 16 ≤ H ∧ a ∈ A ∧ b ∈ A ∧
      (∀ x ∈ A, ∀ y ∈ A, (x + y) / Nat.gcd x y ≤ 2 * H) ∧
      (∀ y ∈ A, ∃ x ∈ ({a, b} : Finset ℕ), x ≠ y ∧ H ≤ (max x y / Nat.gcd x y)^2) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  obtain ⟨⟨a, b⟩, hab, hmax⟩ :=
    (A ×ˢ A).exists_max_image (fun p ↦ height p.1 p.2) (hA.product hA)
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  have bound (x) (hx : x ∈ A) (y) (hy : y ∈ A) : height x y ≤ height a b :=
    hmax (x, y) (mem_product.mpr ⟨hx, hy⟩)
  by_cases hsmall : height a b < 16
  · exact Or.inl (card_le_of_height_lt A (hpos a ha) fun y hy ↦ (bound y hy a ha).trans_lt hsmall)
  have hH : 16 ≤ height a b := Nat.le_of_not_lt hsmall
  refine Or.inr ⟨height a b, a, b, hH, ha, hb, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨hl, hr⟩ := reduced_le_height x y
    have h := bound x hx y hy
    rw [Nat.add_div_of_dvd_right (Nat.gcd_dvd_left x y), two_mul]
    exact add_le_add (hl.trans h) (hr.trans h)
  · intro y hy
    have ht := height_triangle (z := b) (hpos a ha) (hpos y hy)
    rw [height_comm y b] at ht
    obtain ⟨x, hx, hs⟩ : ∃ x ∈ ({a, b} : Finset ℕ), height a b ≤ height x y * height x y := by
      rcases le_total (height a y) (height b y) with h | h
      · exact ⟨b, by simp, ht.trans (Nat.mul_le_mul_right _ h)⟩
      · exact ⟨a, by simp, ht.trans (Nat.mul_le_mul_left _ h)⟩
    refine ⟨x, hx, ?_, by simpa only [sq, height] using hs⟩
    intro hxy
    have h16 := hH.trans hs
    norm_num [hxy, height, Nat.div_self (hpos y hy)] at h16

end E126
