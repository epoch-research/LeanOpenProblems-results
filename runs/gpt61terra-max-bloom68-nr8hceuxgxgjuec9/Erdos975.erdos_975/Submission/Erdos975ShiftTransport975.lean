import Submission.Erdos975PositiveShift975
import Submission.Erdos975WeakUpper975

/-!
# Transport through a polynomial shift

For a natural translation `T`, the shifted polynomial has the original values
at inputs `T+n`.  We prove an exact finite-prefix identity for all divisor
moments and an inequality at arbitrary real cutoffs.  Thus any eventual
`x log^K x` upper bound for a positive-coefficient shift transfers to the
original polynomial, with only a change of constant.
-/

open Polynomial Finset Filter
open scoped Topology
namespace Erdos975ShiftTransport975

open Erdos975Landreau975 Erdos975WeightedSieve975 Erdos975WeakUpper975

/-- Integer translation is exact before the natural truncation. -/
theorem value_taylor (f : ℤ[X]) (T n : ℕ) :
    value ((Polynomial.taylor (T : ℤ)) f) n = value f (T + n) := by
  simp [value, Polynomial.taylor_eval, Nat.cast_add, add_comm]

/-- Exact finite-prefix identity for all fixed divisor moments. -/
theorem fullMoment_shift_exact (f : ℤ[X]) (T N r : ℕ) :
    fullMoment f r ((T + N : ℕ) : ℝ) =
      (∑ n ∈ range T, (tau (value f n) : ℝ) ^ r) +
        fullMoment ((Polynomial.taylor (T : ℤ)) f) r (N : ℝ) := by
  have hset (n : ℕ) : Iic n = range (n + 1) := by
    ext j
    simp only [mem_Iic, mem_range]
    omega
  unfold fullMoment
  simp only [Nat.floor_natCast, hset]
  have h := Finset.sum_range_add (fun n : ℕ ↦ (tau (value f n) : ℝ) ^ r) T (N + 1)
  simpa only [Nat.add_assoc, value_taylor] using h

/-- The full original moment is bounded by its finite prefix plus the shifted
moment at the same real cutoff. -/
theorem fullMoment_le_prefix_add_shift (f : ℤ[X]) (T r : ℕ) (x : ℝ) :
    fullMoment f r x ≤ (∑ n ∈ range T, (tau (value f n) : ℝ) ^ r) +
      fullMoment ((Polynomial.taylor (T : ℤ)) f) r x := by
  let N := ⌊x⌋₊
  have hmono : fullMoment f r x ≤ fullMoment f r ((T + N : ℕ) : ℝ) := by
    unfold fullMoment
    simp only [Nat.floor_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [mem_Iic] at hn ⊢
      dsimp [N]
      omega
    · intro n hn _
      positivity
  rw [fullMoment_shift_exact] at hmono
  have hfloor : fullMoment ((Polynomial.taylor (T : ℤ)) f) r (N : ℝ) =
      fullMoment ((Polynomial.taylor (T : ℤ)) f) r x := by
    simp only [fullMoment, Nat.floor_natCast, N]
  rw [hfloor] at hmono
  exact hmono

/-- The same finite-prefix comparison for the exact sum in the specification. -/
theorem spec_le_prefix_add_shift (f : ℤ[X]) (T : ℕ) (x : ℝ) :
    Erdos975.Erdos975Sum f x ≤ (∑ n ∈ range T, (tau (value f n) : ℝ)) +
      Erdos975.Erdos975Sum ((Polynomial.taylor (T : ℤ)) f) x := by
  simpa only [fullMoment_one_eq_spec, pow_one] using
    fullMoment_le_prefix_add_shift f T 1 x

/-- Any eventual logarithmic-power upper bound for a fixed shift transfers
back to the original sum, with the same exponent. -/
theorem spec_upper_transfer_of_shift (f : ℤ[X]) (T K : ℕ) (A : ℝ) (hA : 0 < A)
    (hshift : ∀ᶠ x : ℝ in atTop,
      Erdos975.Erdos975Sum ((Polynomial.taylor (T : ℤ)) f) x ≤
        A * x * (Real.log x) ^ K) :
    ∃ A' > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      Erdos975.Erdos975Sum f x ≤ A' * x * (Real.log x) ^ K := by
  let P : ℝ := ∑ n ∈ range T, (tau (value f n) : ℝ)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨P + A, by linarith, ?_⟩
  filter_upwards [hshift, eventually_ge_atTop (Real.exp 1)] with x hx hxexp
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxexp
  have hxone : 1 ≤ x := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2 hxexp
  have hunit : (1 : ℝ) ≤ x * (Real.log x) ^ K :=
    one_le_mul_of_one_le_of_one_le hxone (one_le_pow₀ hlog)
  have hpref := spec_le_prefix_add_shift f T x
  change Erdos975.Erdos975Sum f x ≤ P +
    Erdos975.Erdos975Sum ((Polynomial.taylor (T : ℤ)) f) x at hpref
  calc
    Erdos975.Erdos975Sum f x ≤ P +
        Erdos975.Erdos975Sum ((Polynomial.taylor (T : ℤ)) f) x := hpref
    _ ≤ P + A * x * (Real.log x) ^ K := add_le_add_right hx P
    _ ≤ (P + A) * x * (Real.log x) ^ K := by
      nlinarith [mul_nonneg hP (sub_nonneg.mpr hunit)]

#print axioms value_taylor
#print axioms fullMoment_shift_exact
#print axioms fullMoment_le_prefix_add_shift
#print axioms spec_le_prefix_add_shift
#print axioms spec_upper_transfer_of_shift

end Erdos975ShiftTransport975
