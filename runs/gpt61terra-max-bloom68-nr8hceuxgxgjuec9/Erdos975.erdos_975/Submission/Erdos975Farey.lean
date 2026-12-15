import FormalConjecturesUtil

/-!
# A unimodular formulation of the Selmer cubic middle divisors

These are finite algebraic identities; the required lattice-point asymptotic
is not proved.  The quotient and remainder enumeration is independently
checked in `erdos975_checks.py`.
-/

namespace Erdos975Farey

/-- An exact polynomial identity behind the determinant formulation. -/
theorem cubic_unimodular_identity (n a b r s t : ℤ) :
    n ^ 3 - n - 1 - (a * n + r) * (b * n + s) =
      n * (n * (n - a * b) - (a * s + b * r + t + 1)) -
        (r * s + 1 - n * t) := by
  ring

/-- With determinant `-1`, the factor equation is equivalent to the extra
linear-in-`t` condition. -/
theorem factor_equivalence (n a b r s t : ℤ) (hn : n ≠ 0)
    (hdet : r * s + 1 = n * t) :
    (a * n + r) * (b * n + s) = n ^ 3 - n - 1 ↔
      n * (n - a * b) = a * s + b * r + t + 1 := by
  have hid := cubic_unimodular_identity n a b r s t
  constructor
  · intro hprod
    have hz : n * (n * (n - a * b) - (a * s + b * r + t + 1)) = 0 := by
      calc
        _ = n ^ 3 - n - 1 - (a * n + r) * (b * n + s) +
              (r * s + 1 - n * t) := by ring
        _ = 0 := by rw [hprod, hdet]; ring
    rcases mul_eq_zero.mp hz with hbad | heq
    · exact False.elim (hn hbad)
    · exact sub_eq_zero.mp heq
  · intro heq
    rw [heq, sub_self, mul_zero, hdet, sub_self, sub_zero] at hid
    exact sub_eq_zero.mp hid |>.symm

/-- The fourth entry of a determinant `-1` matrix is also between `1` and `n`. -/
theorem determinant_entry_bounds (n r s t : ℤ) (hn : 2 ≤ n)
    (hr : 1 ≤ r ∧ r < n) (hs : 1 ≤ s ∧ s < n)
    (hdet : r * s + 1 = n * t) : 1 ≤ t ∧ t < n := by
  have hmul : r * s ≤ (n - 1) * (n - 1) := by
    apply mul_le_mul (by omega : r ≤ n - 1) (by omega : s ≤ n - 1)
      (by omega : 0 ≤ s) (by omega : 0 ≤ n - 1)
  constructor <;> nlinarith

/-- The coarse cell bound for the two quotient variables. -/
theorem quotient_cell_bounds (n a b r s t : ℤ) (hn : 1 ≤ n)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 1 ≤ r ∧ r < n)
    (hs : 1 ≤ s ∧ s < n) (ht : 1 ≤ t ∧ t < n)
    (heq : n * (n - a * b) = a * s + b * r + t + 1) :
    a * b < n ∧ n ≤ a * b + a + b := by
  have has : a * s ≤ a * (n - 1) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hbr : b * r ≤ b * (n - 1) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hpos : 0 < n * (n - a * b) := by nlinarith
  have hdiff : 0 < n - a * b := by nlinarith
  have hupper : n * (n - a * b) < n * (a + b + 1) := by nlinarith
  have hdiffupper : n - a * b < a + b + 1 := by nlinarith
  constructor <;> omega

#print axioms cubic_unimodular_identity
#print axioms factor_equivalence
#print axioms determinant_entry_bounds
#print axioms quotient_cell_bounds

end Erdos975Farey
