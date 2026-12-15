import Mathlib

/-!
Finite algebra for the two cubic slices `n³ - 3n + 1` and
`n³ - 3c²n + c³`.  These exact identities and divisibility consequences
are not a polynomial divisor-sum asymptotic.
-/

namespace Erdos975CubicSliceResultant975

variable {R : Type*} [CommRing R]

def cubic (n : R) : R := n ^ 3 - 3 * n + 1

def binary (n c : R) : R := n ^ 3 - 3 * c ^ 2 * n + c ^ 3

def sliceResultant (c : R) : R :=
  (c - 1) ^ 3 * (c ^ 3 - 3 * c ^ 2 - 6 * c - 1) *
    (c ^ 3 + 6 * c ^ 2 + 3 * c - 1)

def leftBezout (n c : R) : R :=
  (c - 1) ^ 2 * (26 * c ^ 4 - 3 * c ^ 3 * n + 52 * c ^ 3 -
    9 * c ^ 2 * n ^ 2 - 6 * c ^ 2 * n + 24 * c ^ 2 -
    18 * c * n ^ 2 - 6 * c * n - 2 * c - 9 * n ^ 2 - 3 * n - 1)

def rightBezout (n c : R) : R :=
  (c - 1) ^ 2 * (c ^ 4 + 3 * c ^ 3 * n + 2 * c ^ 3 +
    9 * c ^ 2 * n ^ 2 + 6 * c ^ 2 * n - 24 * c ^ 2 +
    18 * c * n ^ 2 + 6 * c * n - 52 * c + 9 * n ^ 2 + 3 * n - 26)

/-- Scaling the input and the transverse coordinate together preserves the
cubic equation up to the cube of the scale. -/
theorem binary_scaled (n c : R) : binary (c * n) c = c ^ 3 * cubic n := by
  unfold binary cubic
  ring

/-- Scaling both coordinates of the binary form multiplies it by the
cube of the scale.  This is used when a common prime divides both
coordinates; it is a finite identity, not a divisor-sum estimate. -/
theorem binary_homogeneous (n c t : R) :
    binary (t * n) (t * c) = t ^ 3 * binary n c := by
  unfold binary
  ring

/-- The two slice values are congruent modulo every divisor of `c - 1`. -/
theorem binary_sub_cubic (n c : R) :
    binary n c - cubic n = (c - 1) * (c ^ 2 + c + 1 - 3 * (c + 1) * n) := by
  unfold binary cubic
  ring

/-- Exact matching of ordinary divisibility tests, not just their densities. -/
theorem ordinary_divisibility_matching (n c q : ℤ) (h : q ∣ c - 1) :
    q ∣ binary n c ↔ q ∣ cubic n := by
  have hd : q ∣ binary n c - cubic n := by
    rw [binary_sub_cubic]
    exact dvd_mul_of_dvd_left h _
  constructor
  · intro hb
    have hc := dvd_sub hb hd
    simpa using hc
  · intro hc
    have hb := dvd_add hd hc
    simpa using hb

open Classical in
/-- Simultaneous weighted matching of all ordinary-divisor tests in a finite
family of moduli dividing the same coefficient shift. -/
theorem finite_ordinary_divisor_matching (s : Finset ℤ) (n c Q : ℤ) (w : ℤ → ℝ)
    (hQ : Q ∣ c - 1) (hs : ∀ q ∈ s, q ∣ Q) :
    (∑ q ∈ s, if q ∣ binary n c then w q else 0) =
      ∑ q ∈ s, if q ∣ cubic n then w q else 0 := by
  apply Finset.sum_congr rfl
  intro q hq
  simp only [ordinary_divisibility_matching n c q ((hs q hq).trans hQ)]

/-- Unit scaling gives a bijection of the root conditions, even over a
finite ring with zero divisors. -/
theorem binary_scaled_root_iff (n : R) (u : Rˣ) :
    binary ((u : R) * n) (u : R) = 0 ↔ cubic n = 0 := by
  rw [binary_scaled]
  constructor
  · intro h
    apply (u.isUnit.pow 3).mul_left_cancel
    simpa using h
  · intro h
    rw [h, mul_zero]

open Classical in
/-- A unit transverse coefficient gives exactly the same number of roots in
any finite commutative ring; in particular this applies to `ZMod q` whenever
`c` is coprime to `q`. -/
theorem finite_root_count_under_unit [Fintype R] (u : Rˣ) :
    (Finset.univ.filter fun n : R => cubic n = 0).card =
      (Finset.univ.filter fun n : R => binary n (u : R) = 0).card := by
  apply Finset.card_bij (fun n _ => (u : R) * n)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
    exact (binary_scaled_root_iff n u).mpr hn
  · intro a ha b hb hab
    exact u.isUnit.mul_right_injective hab
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    let x : R := (↑(u⁻¹) : R) * y
    have hx : (u : R) * x = y := by simp [x]
    refine ⟨x, ?_, hx⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply (binary_scaled_root_iff x u).mp
    simpa only [hx] using hy

/-- An explicit Bézout certificate valid in every commutative ring,
including rings with zero divisors. -/
theorem cubic_slice_bezout (n c : R) :
    leftBezout n c * cubic n + rightBezout n c * binary n c =
      sliceResultant c := by
  unfold leftBezout rightBezout cubic binary sliceResultant
  ring

/-- A common divisor of two actual slice values divides the explicit
resultant certificate. -/
theorem common_dvd_sliceResultant (n c k : ℤ)
    (h₁ : k ∣ cubic n) (h₂ : k ∣ binary n c) : k ∣ sliceResultant c := by
  have h : k ∣ leftBezout n c * cubic n + rightBezout n c * binary n c :=
    dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)
  rwa [cubic_slice_bezout] at h

private theorem first_factor_ne_zero (c : ℤ) : c ^ 3 - 3 * c ^ 2 - 6 * c - 1 ≠ 0 := by
  intro h
  have hm : c * (c ^ 2 - 3 * c - 6) = 1 := by
    calc
      c * (c ^ 2 - 3 * c - 6) = (c ^ 3 - 3 * c ^ 2 - 6 * c - 1) + 1 := by ring
      _ = 1 := by rw [h]; norm_num
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hm with hc | hc <;>
    rw [hc] at h <;> norm_num at h

private theorem second_factor_ne_zero (c : ℤ) : c ^ 3 + 6 * c ^ 2 + 3 * c - 1 ≠ 0 := by
  intro h
  have hm : c * (c ^ 2 + 6 * c + 3) = 1 := by
    calc
      c * (c ^ 2 + 6 * c + 3) = (c ^ 3 + 6 * c ^ 2 + 3 * c - 1) + 1 := by ring
      _ = 1 := by rw [h]; norm_num
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hm with hc | hc <;>
    rw [hc] at h <;> norm_num at h

/-- Distinct integral transverse slices have a nonzero resultant. -/
theorem sliceResultant_ne_zero (c : ℤ) (hc : c ≠ 1) : sliceResultant c ≠ 0 := by
  unfold sliceResultant
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (sub_ne_zero.mpr hc))
    (first_factor_ne_zero c)) (second_factor_ne_zero c)

/-- At any modulus not dividing the resultant, the two values cannot both
vanish modulo that modulus. -/
theorem not_common_mod_root (n c k : ℤ) (hk : ¬ k ∣ sliceResultant c) :
    ¬ (k ∣ cubic n ∧ k ∣ binary n c) := by
  rintro ⟨h₁, h₂⟩
  exact hk (common_dvd_sliceResultant n c k h₁ h₂)

#print axioms binary_scaled
#print axioms binary_homogeneous
#print axioms binary_sub_cubic
#print axioms ordinary_divisibility_matching
#print axioms finite_ordinary_divisor_matching
#print axioms binary_scaled_root_iff
#print axioms finite_root_count_under_unit
#print axioms cubic_slice_bezout
#print axioms common_dvd_sliceResultant
#print axioms sliceResultant_ne_zero
#print axioms not_common_mod_root

end Erdos975CubicSliceResultant975
