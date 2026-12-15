import Submission.Erdos975RootMajorant975

/-!
# Polynomial-value cutoffs without coefficient sign restrictions

The absolute coefficients give an explicit power bound valid uniformly on
`0 ≤ n ≤ N` for every `N ≥ 2`.  It covers zero and negative polynomial values
exactly as in the specification's natural-floor convention, without needing
a positivity assumption or a shift.
-/

open Polynomial Finset Filter
namespace Erdos975PolynomialCutoff975

open Erdos975RootMajorant975

/-- A coefficient-dependent exponent sufficient for every natural cutoff. -/
def coefficientPower (f : ℤ[X]) : ℕ :=
  (∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs) + f.natDegree

/-- A uniform size bound for the truncated integer value, including zero and
negative values, and allowing arbitrary signs among the coefficients. -/
theorem value_le_cutoff_pow (f : ℤ[X]) (N n : ℕ) (hN : 2 ≤ N) (hn : n ≤ N) :
    (f.eval (n : ℤ)).toNat ≤ N ^ coefficientPower f := by
  let B := ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs
  have heval : f.eval (n : ℤ) ≤ ((B * N ^ f.natDegree : ℕ) : ℤ) := by
    rw [Polynomial.eval_eq_sum_range]
    dsimp [B]
    simp only [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hiD : i ≤ f.natDegree := by simpa using hi
    have hp : (n : ℤ) ^ i ≤ (N : ℤ) ^ f.natDegree := by
      have hnat : n ^ i ≤ N ^ f.natDegree :=
        (Nat.pow_le_pow_left hn i).trans (Nat.pow_le_pow_right (by omega) hiD)
      exact_mod_cast hnat
    calc
      f.coeff i * (n : ℤ) ^ i ≤ ((f.coeff i).natAbs : ℤ) * (n : ℤ) ^ i :=
        mul_le_mul_of_nonneg_right Int.le_natAbs (by positivity)
      _ ≤ ((f.coeff i).natAbs : ℤ) * (N : ℤ) ^ f.natDegree :=
        mul_le_mul_of_nonneg_left hp (by positivity)
  have hB : B ≤ N ^ B := (le_two_pow B).trans (Nat.pow_le_pow_left hN B)
  apply (Int.toNat_le).mpr
  calc
    f.eval (n : ℤ) ≤ ((B * N ^ f.natDegree : ℕ) : ℤ) := heval
    _ ≤ ((N ^ B * N ^ f.natDegree : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_le_mul_right _ hB)
    _ = ((N ^ coefficientPower f : ℕ) : ℤ) := by
      dsimp [coefficientPower, B]
      rw [pow_add]

/-- Eventual positivity can be made global after a fixed natural shift. -/
theorem exists_positive_shift (f : ℤ[X])
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∃ T : ℕ, ∀ n : ℕ, 1 ≤ ((Polynomial.taylor (T : ℤ)) f).eval (n : ℤ) := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hpos.natCast_atTop
  refine ⟨T, ?_⟩
  intro n
  rw [Polynomial.taylor_eval]
  have := hT (n + T) (by omega)
  simpa using this

#print axioms value_le_cutoff_pow
#print axioms exists_positive_shift

end Erdos975PolynomialCutoff975
