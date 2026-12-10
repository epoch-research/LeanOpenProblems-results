import Submission.PolynomialReduction

/-!
# Root counts for primitive linear polynomials

For `f = C (a : ℤ) * X + C b` with coprime coefficients, the number of roots
modulo a positive integer `d` is `1` if `a` and `d` are coprime, and `0`
otherwise. Multiplication by a unit of `ZMod d` gives existence and uniqueness
in the first case; primitivity rules out roots in the second case.

The results include `d = 1`. They apply, in particular, to positive slopes,
but the counting statements do not need the assumption `0 < a`. The residue
sum is consequently the count of positive integers at most `N` coprime to
`a`, and is at most `N`. No harmonic asymptotic is asserted here.
-/

open Polynomial

namespace Erdos975

/-- Evaluating the linear polynomial in the divisibility predicate. -/
@[simp] lemma polynomialDivisibility_linear_iff (a : ℕ) (b : ℤ) (d n : ℕ) :
    polynomialDivisibility (C (a : ℤ) * X + C b) d n ↔
      (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + b := by
  simp [polynomialDivisibility]

/-- A root of a primitive linear polynomial forces its slope to be coprime
to the modulus. This implication does not require a positive modulus. -/
lemma coprime_of_primitive_linear_root {a d n : ℕ} {b : ℤ}
    (hab : IsCoprime (a : ℤ) b)
    (hn : polynomialDivisibility (C (a : ℤ) * X + C b) d n) :
    Nat.Coprime a d := by
  have hdiv : (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + b :=
    (polynomialDivisibility_linear_iff a b d n).mp hn
  exact ((hab.mul_add_left_right (n : ℤ)).of_isCoprime_of_dvd_right hdiv).natCoprime

/-- An invertible slope gives exactly one representative of a linear root
in `[0,d)`, even when `d = 1`. Primitivity of the coefficients is not needed. -/
lemma existsUnique_linear_root (a : ℕ) (b : ℤ) {d : ℕ}
    (hd : 0 < d) (had : Nat.Coprime a d) :
    ∃! n : ℕ, n < d ∧ polynomialDivisibility (C (a : ℤ) * X + C b) d n := by
  have : NeZero d := ⟨hd.ne'⟩
  have hu : IsUnit (a : ZMod d) := (ZMod.isUnit_iff_coprime a d).mpr had
  obtain ⟨r, hr⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp hu).2 (-(b : ZMod d))
  have hcast (n : ℕ) :
      polynomialDivisibility (C (a : ℤ) * X + C b) d n ↔
        (a : ZMod d) * (n : ZMod d) = -(b : ZMod d) := by
    rw [polynomialDivisibility_linear_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, add_eq_zero_iff_eq_neg]
  refine ⟨r.val, ⟨r.val_lt, (hcast r.val).mpr ?_⟩, ?_⟩
  · simpa only [ZMod.natCast_zmod_val] using hr
  · intro n hn
    have hnr : (n : ZMod d) = r :=
      hu.mul_left_cancel (((hcast n).mp hn.2).trans hr.symm)
    simpa only [ZMod.val_natCast_of_lt hn.1] using congrArg ZMod.val hnr

/-- Exact root counts for primitive linear polynomials. In particular this
applies to every primitive positive-slope linear polynomial. -/
theorem residueCount_primitive_linear (a : ℕ) (b : ℤ)
    (hab : IsCoprime (a : ℤ) b) {d : ℕ} (hd : 0 < d) :
    residueCount (polynomialDivisibility (C (a : ℤ) * X + C b)) d =
      if Nat.Coprime a d then 1 else 0 := by
  by_cases had : Nat.Coprime a d
  · rw [if_pos had, residueCount, Finset.card_eq_one_iff_existsUnique]
    simpa only [Finset.mem_filter, Finset.mem_range] using
      existsUnique_linear_root a b hd had
  · rw [if_neg had, residueCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n _ hn
    exact had (coprime_of_primitive_linear_root hab hn)

/-- The same formula with primitivity expressed using natural-number gcd. -/
theorem residueCount_primitive_linear_of_natCoprime (a : ℕ) (b : ℤ)
    (hab : Nat.Coprime a b.natAbs) {d : ℕ} (hd : 0 < d) :
    residueCount (polynomialDivisibility (C (a : ℤ) * X + C b)) d =
      if Nat.Coprime a d then 1 else 0 := by
  apply residueCount_primitive_linear a b _ hd
  exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using hab)

/-- The unweighted residue sum counts the positive moduli at most `N` that
are coprime to the slope. The statement also includes `N = 0`. -/
theorem residueSum_primitive_linear_eq_card (a : ℕ) (b : ℤ)
    (hab : IsCoprime (a : ℤ) b) (N : ℕ) :
    residueSum (polynomialDivisibility (C (a : ℤ) * X + C b)) N =
      (((Finset.Icc 1 N).filter (fun d ↦ Nat.Coprime a d)).card : ℝ) := by
  rw [residueSum, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro d hd
  rw [residueCount_primitive_linear a b hab (by
    have := (Finset.mem_Icc.mp hd).1
    omega)]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- A uniform linear bound for the residue sum of a primitive linear
polynomial, with the explicit constant `1`. -/
theorem residueSum_primitive_linear_le (a : ℕ) (b : ℤ)
    (hab : IsCoprime (a : ℤ) b) (N : ℕ) :
    residueSum (polynomialDivisibility (C (a : ℤ) * X + C b)) N ≤ (N : ℝ) := by
  rw [residueSum_primitive_linear_eq_card a b hab N]
  exact_mod_cast (show ((Finset.Icc 1 N).filter (fun d ↦ Nat.Coprime a d)).card ≤ N from
    calc
      _ ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      _ = N := by simp)

end Erdos975
