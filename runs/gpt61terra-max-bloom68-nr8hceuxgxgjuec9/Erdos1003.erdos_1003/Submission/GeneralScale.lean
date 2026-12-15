import Submission.PrimeHeight

/-!
# Exact overlap criterion for common scaling

For positive equal-totient inputs, common scaling preserves the equality
exactly when the scale meets the two inputs in the same prime support.
This characterizes a family of transformations but does not prove an
unbounded family of unit-shift equalities.
-/

namespace Erdos1003.GeneralScale

open Erdos1003.PrimeHeight

/-- The common scaling preserves the totient equality exactly when the two
gcds with the scale have the same prime support. -/
theorem scale_iff_equal_gcd_support {d x y : ℕ} (hd : 0 < d) (_hx : 0 < x) (hy : 0 < y)
    (hphi : Nat.totient x = Nat.totient y) :
    Nat.totient (d*x) = Nat.totient (d*y) ↔
      (Nat.gcd d x).primeFactors = (Nat.gcd d y).primeFactors := by
  let u := Nat.gcd d x
  let v := Nat.gcd d y
  have hu : 0 < u := Nat.gcd_pos_of_pos_left _ hd
  have hv : 0 < v := Nat.gcd_pos_of_pos_left _ hd
  have hpos : 0 < Nat.totient (d*y) := Nat.totient_pos.mpr (mul_pos hd hy)
  have h1 := Nat.totient_gcd_mul_totient_mul d x
  have h2 := Nat.totient_gcd_mul_totient_mul d y
  change Nat.totient u * Nat.totient (d*x) = Nat.totient d * Nat.totient x * u at h1
  change Nat.totient v * Nat.totient (d*y) = Nat.totient d * Nat.totient y * v at h2
  change Nat.totient (d*x) = Nat.totient (d*y) ↔ u.primeFactors = v.primeFactors
  rw [← normalized_totient_eq_iff_support_eq hu hv]
  constructor
  · intro hscale
    rw [hscale, hphi] at h1
    have h3 := congrArg (fun z : ℕ => z*v) h1
    have h4 := congrArg (fun z : ℕ => z*u) h2
    have hprod : (Nat.totient u * v) * Nat.totient (d*y) =
        (Nat.totient v * u) * Nat.totient (d*y) := by nlinarith [h3, h4]
    exact Nat.mul_right_cancel hpos hprod
  · intro hrat
    rw [hphi] at h1
    have h3 := congrArg (fun z : ℕ => z * Nat.totient v) h1
    have h4 := congrArg (fun z : ℕ => z * Nat.totient u) h2
    have ht := congrArg (fun z : ℕ => z * (Nat.totient d * Nat.totient y)) hrat
    have hprod : (Nat.totient u * Nat.totient v) * Nat.totient (d*x) =
        (Nat.totient u * Nat.totient v) * Nat.totient (d*y) := by nlinarith [h3, h4, ht]
    exact Nat.mul_left_cancel (mul_pos (Nat.totient_pos.mpr hu) (Nat.totient_pos.mpr hv)) hprod

/-- Equivalently, every prime dividing the scale must divide either both
inputs or neither. -/
theorem scale_iff_overlap {d x y : ℕ} (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (hphi : Nat.totient x = Nat.totient y) :
    Nat.totient (d*x) = Nat.totient (d*y) ↔
      ∀ p, Nat.Prime p → p ∣ d → (p ∣ x ↔ p ∣ y) := by
  rw [scale_iff_equal_gcd_support hd hx hy hphi]
  have hux : Nat.gcd d x ≠ 0 := (Nat.gcd_pos_of_pos_left x hd).ne'
  have huy : Nat.gcd d y ≠ 0 := (Nat.gcd_pos_of_pos_left y hd).ne'
  constructor
  · intro he p hp hpd
    have hxmem : p ∈ (Nat.gcd d x).primeFactors ↔ p ∣ x := by
      simp [Nat.mem_primeFactors, hp, hpd, hux, Nat.dvd_gcd_iff]
    have hymem : p ∈ (Nat.gcd d y).primeFactors ↔ p ∣ y := by
      simp [Nat.mem_primeFactors, hp, hpd, huy, Nat.dvd_gcd_iff]
    rw [← hxmem, ← hymem, he]
  · intro he
    ext p
    by_cases hp : Nat.Prime p
    · by_cases hpd : p ∣ d
      · have hxmem : p ∈ (Nat.gcd d x).primeFactors ↔ p ∣ x := by
          simp [Nat.mem_primeFactors, hp, hpd, hux, Nat.dvd_gcd_iff]
        have hymem : p ∈ (Nat.gcd d y).primeFactors ↔ p ∣ y := by
          simp [Nat.mem_primeFactors, hp, hpd, huy, Nat.dvd_gcd_iff]
        rw [hxmem, hymem]
        exact he p hp hpd
      · simp [Nat.mem_primeFactors, Nat.dvd_gcd_iff, hpd]
    · simp [Nat.mem_primeFactors, hp]

end Erdos1003.GeneralScale
