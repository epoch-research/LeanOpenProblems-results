import Submission.GPY.ErrorMultiplicity
import Submission.GPY.DivisorHarmonic

/-!
# The GPY weighted harmonic error factor

This combines the exact lcm grouping, the squarefree root and pair bounds,
and the elementary harmonic divisor estimate.  For coefficients bounded by
`B` and supported on squarefree integers, the Cauchy factor satisfies

`∑_{q ≤ Y} W(q)^2/q ≤ B^4 (1 + log Y)^( (3|S|)^2 )`.

The remaining other factor is the sum of prime-progression errors.  Bounding
that factor at a power-saving-in-logarithms level is the (still unproved here)
Bombieri–Vinogradov input.
-/

open Finset
open scoped BigOperators ArithmeticFunction.omega ArithmeticFunction.Moebius

namespace GPY.ErrorHarmonic

open GPY.DivisorExpansion GPY.WeightedErrors GPY.ErrorMultiplicity GPY.DivisorHarmonic

/-- GPY's coefficient is at most the appropriate power of `log R`, uniformly
on the truncated range. -/
theorem abs_gpyCoefficient_le (R ell : ℕ) (S : Finset ℕ) (d : ℕ)
    (hd : d ∈ Finset.Icc 1 R) :
    |gpyCoefficient R ell S d| ≤ Real.log (R : ℝ) ^ (S.card + ell) := by
  have hd' := Finset.mem_Icc.mp hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd'.1
  have hdpos : (0 : ℝ) < d := by linarith
  have hRd : (d : ℝ) ≤ R := by exact_mod_cast hd'.2
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hratio : 1 ≤ (R : ℝ) / (d : ℝ) := (one_le_div₀ hdpos).2 hRd
  have hratle : (R : ℝ) / (d : ℝ) ≤ R := div_le_self hR0 hd1
  have hlog0 : 0 ≤ Real.log ((R : ℝ) / (d : ℝ)) := Real.log_nonneg hratio
  have hlogle : Real.log ((R : ℝ) / (d : ℝ)) ≤ Real.log (R : ℝ) :=
    Real.log_le_log (by positivity) hratle
  have hp : Real.log ((R : ℝ) / (d : ℝ)) ^ (S.card + ell) ≤
      Real.log (R : ℝ) ^ (S.card + ell) := pow_le_pow_left₀ hlog0 hlogle _
  have hfac : (1 : ℝ) ≤ ((S.card + ell).factorial : ℝ) := by
    exact_mod_cast (Nat.factorial_pos (S.card + ell))
  have hfac1 : 1 / ((S.card + ell).factorial : ℝ) ≤ 1 := by
    simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hfac
  have hmu : |(μ d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  unfold gpyCoefficient
  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hlog0,
    abs_of_nonneg (by positivity : 0 ≤ 1 / ((S.card + ell).factorial : ℝ))]
  calc
    _ ≤ (1 : ℝ) * (1 * Real.log (R : ℝ) ^ (S.card + ell)) := by
      gcongr
    _ = _ := by ring

/-- Effective harmonic bound for the lcm-weighted Cauchy factor, for any
squarefree-supported coefficients. -/
theorem lcmWeight_sq_harmonic_le (R h Y : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hw : ∀ d ∈ Finset.Icc 1 R, |w d| ≤ B)
    (hsupp : ∀ d, ¬ Squarefree d → w d = 0) :
    (∑ q ∈ Finset.Icc 1 Y, (lcmWeight R h S w q) ^ 2 / (q : ℝ)) ≤
      B ^ 4 * (1 + Real.log (Y : ℝ)) ^ ((3 * S.card) ^ 2) := by
  classical
  let Q := Finset.Icc 1 Y
  let Qsf := Q.filter Squarefree
  let a : ℕ := 3 * S.card
  have hfilter :
      (∑ q ∈ Qsf, (lcmWeight R h S w q) ^ 2 / (q : ℝ)) =
        ∑ q ∈ Q, (lcmWeight R h S w q) ^ 2 / (q : ℝ) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    have hn : ¬ Squarefree q := by
      intro hsq
      exact hnot (Finset.mem_filter.mpr ⟨hq, hsq⟩)
    rw [lcmWeight_eq_zero_of_not_squarefree R h q S w hsupp hn]
    simp
  have hterm : ∀ q ∈ Qsf,
      (lcmWeight R h S w q) ^ 2 / (q : ℝ) ≤
        B ^ 4 * (((a ^ 2) ^ ω q : ℕ) : ℝ) / (q : ℝ) := by
    intro q hq
    have hb := lcmWeight_le R h q S w B hB hw hsupp
    have hnonneg := lcmWeight_nonneg R h S w q
    have hsquare : (lcmWeight R h S w q) ^ 2 ≤
        (B ^ 2 * (((a ^ ω q : ℕ) : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hnonneg hb 2
    calc
      _ ≤ (B ^ 2 * (((a ^ ω q : ℕ) : ℝ))) ^ 2 / (q : ℝ) :=
        div_le_div_of_nonneg_right hsquare (Nat.cast_nonneg q)
      _ = _ := by
        push_cast
        rw [mul_pow, show (B ^ 2) ^ 2 = B ^ 4 by ring]
        have hp : ((a : ℝ) ^ ω q) ^ 2 = ((a : ℝ) ^ 2) ^ ω q := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        rw [hp]
  rw [← hfilter]
  calc
    _ ≤ ∑ q ∈ Qsf, B ^ 4 * (((a ^ 2) ^ ω q : ℕ) : ℝ) / (q : ℝ) :=
      Finset.sum_le_sum hterm
    _ = B ^ 4 * ∑ q ∈ Qsf, (((a ^ 2) ^ ω q : ℕ) : ℝ) / (q : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ ≤ B ^ 4 * (1 + Real.log (Y : ℝ)) ^ (a ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_squarefree_factorWeight_le_log (a ^ 2) Y)
        (pow_nonneg hB _)
    _ = _ := rfl

/-- The same bound instantiated with the explicit GPY weight. -/
theorem gpy_lcmWeight_sq_harmonic_le (R ell h Y : ℕ) (S : Finset ℕ) :
    (∑ q ∈ Finset.Icc 1 Y,
      (lcmWeight R h S (gpyCoefficient R ell S) q) ^ 2 / (q : ℝ)) ≤
      (Real.log (R : ℝ) ^ (S.card + ell)) ^ 4 *
        (1 + Real.log (Y : ℝ)) ^ ((3 * S.card) ^ 2) := by
  apply lcmWeight_sq_harmonic_le R h Y S (gpyCoefficient R ell S)
  · exact pow_nonneg (Real.log_natCast_nonneg R) _
  · intro d hd
    exact abs_gpyCoefficient_le R ell S d hd
  · exact gpyCoefficient_squarefree_support R ell S

#print axioms abs_gpyCoefficient_le
#print axioms lcmWeight_sq_harmonic_le
#print axioms gpy_lcmWeight_sq_harmonic_le

end GPY.ErrorHarmonic
