import FormalConjecturesUtil

/-!
# The square-zero quotient identity for lifted ring lines

These elementary ring lemmas are the algebraic input to the composite-ring
obstruction.  The accompanying asymptotic counting argument is a separate
paper proof; this file does not prove an Erdős 30 estimate.
-/

namespace Erdos30RingLine

/-- An annihilator of a difference of two units also annihilates the
    difference of their inverses. -/
lemma unit_inv_difference_mul {R : Type*} [CommRing R] (u v : Rˣ) (d : R)
    (h : d * ((u : R) - (v : R)) = 0) :
    d * (((u⁻¹ : Rˣ) : R) - ((v⁻¹ : Rˣ) : R)) = 0 := by
  have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by simp
  have hv : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := by simp
  have h' := congrArg (fun z : R => z * ((u⁻¹ : Rˣ) : R) * ((v⁻¹ : Rˣ) : R)) h
  simp only [zero_mul] at h'
  linear_combination -h' + (d * ((v⁻¹ : Rˣ) : R)) * hu +
    (-d * ((u⁻¹ : Rˣ) : R)) * hv

/-- If two ordered unit pairs have the same additive displacement `d`, and
    `d` annihilates the difference of their starting points, then their
    multiplicative quotients coincide. -/
theorem shifted_unit_quotient_eq {R : Type*} [CommRing R] (u v u' v' : Rˣ) (d : R)
    (h₁ : (u : R) = (v : R) + d) (h₂ : (u' : R) = (v' : R) + d)
    (hann : d * ((v : R) - (v' : R)) = 0) :
    u * v⁻¹ = u' * v'⁻¹ := by
  have h := unit_inv_difference_mul v v' d hann
  have hmul : d * ((v⁻¹ : Rˣ) : R) = d * ((v'⁻¹ : Rˣ) : R) := by
    apply sub_eq_zero.mp
    simpa only [mul_sub] using h
  have hv : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := by simp
  have hv' : (v' : R) * ((v'⁻¹ : Rˣ) : R) = 1 := by simp
  apply Units.ext
  change (u : R) * ((v⁻¹ : Rˣ) : R) = (u' : R) * ((v'⁻¹ : Rˣ) : R)
  rw [h₁, h₂, add_mul, add_mul, hv, hv', hmul]

/-- The binomial formula for a square-zero displacement. -/
lemma one_add_pow_of_sq_zero {R : Type*} [CommRing R] (d : R) (n : ℕ)
    (hsq : d * d = 0) : (1 + d) ^ n = 1 + (n : R) * d := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ]
      linear_combination (n : R) * hsq

/-- The quotient of two units differing by a square-zero element annihilated
    by `n` has order dividing `n`. -/
theorem square_zero_quotient_torsion {R : Type*} [CommRing R]
    (u v : Rˣ) (d : R) (n : ℕ)
    (heq : (u : R) = (v : R) + d) (hsq : d * d = 0)
    (hann : (n : R) * d = 0) : (u * v⁻¹) ^ n = 1 := by
  let w : R := d * ((v⁻¹ : Rˣ) : R)
  have hsqw : w * w = 0 := by
    dsimp [w]
    linear_combination (((v⁻¹ : Rˣ) : R) ^ 2) * hsq
  have hannw : (n : R) * w = 0 := by
    dsimp [w]
    linear_combination ((v⁻¹ : Rˣ) : R) * hann
  have hquot : ((u * v⁻¹ : Rˣ) : R) = 1 + w := by
    dsimp [w]
    change (u : R) * ((v⁻¹ : Rˣ) : R) = 1 + d * ((v⁻¹ : Rˣ) : R)
    rw [heq, add_mul]
    simp
  apply Units.ext
  change (((u * v⁻¹ : Rˣ) : R) ^ n) = 1
  rw [hquot, one_add_pow_of_sq_zero w n hsqw, hannw, add_zero]

#print axioms shifted_unit_quotient_eq
#print axioms square_zero_quotient_torsion

end Erdos30RingLine
