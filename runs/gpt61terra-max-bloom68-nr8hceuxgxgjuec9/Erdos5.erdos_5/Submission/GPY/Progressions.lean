import Submission.GPY.DivisorExpansion

/-!
# The GPY prime-weighted moment and progression errors

This file proves a finite, effective reduction of the prime-weighted GPY
moment to reduced-residue progression errors.  It neither assumes nor proves
Bombieri–Vinogradov.  The final inequality retains the lcm multiplicities and
root counts explicitly; bounding that weighted sum is one of the analytic
steps left for a full proof.
-/

open Finset
open scoped BigOperators

namespace GPY.Progressions

open GPY.DivisorExpansion

/-- Prime-log sum in `(X+h,2X+h]`, with the residue encoded by `n ≡ a`. -/
noncomputable def primeProgression (X q a h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc X (2 * X),
    if n % q = a then Detector.theta (n + h) else 0

/-- The exact discrepancy from the equidistribution main term. -/
noncomputable def progressionError (X q a h : ℕ) : ℝ :=
  primeProgression X q a h - (X : ℝ) / (q.totient : ℝ)

/-- The sum of errors over the reduced roots of the tuple polynomial. -/
noncomputable def rootError (X q h : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ a ∈ reducedRoots q S h, progressionError X q a h

/-- The exact local main term. -/
noncomputable def rootMain (X q h : ℕ) (S : Finset ℕ) : ℝ :=
  ((reducedRoots q S h).card : ℝ) * ((X : ℝ) / (q.totient : ℝ))

theorem root_sum_eq_main_add_error (X q h : ℕ) (S : Finset ℕ) :
    (∑ a ∈ reducedRoots q S h, primeProgression X q a h) =
      rootMain X q h S + rootError X q h S := by
  classical
  simp only [rootMain, rootError, progressionError, Finset.sum_sub_distrib,
    Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-- All reduced root errors are bounded by a common progression-error bound. -/
theorem rootError_bound (X q h : ℕ) (S : Finset ℕ) (E : ℝ)
    (hE : ∀ a : ℕ, a < q → Nat.Coprime (a + h) q →
      |progressionError X q a h| ≤ E) :
    |rootError X q h S| ≤ ((reducedRoots q S h).card : ℝ) * E := by
  classical
  unfold rootError
  calc
    _ ≤ ∑ a ∈ reducedRoots q S h, |progressionError X q a h| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ reducedRoots q S h, E := by
      apply Finset.sum_le_sum
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      have haroot := Finset.mem_filter.mp ha'.1
      exact hE a (Finset.mem_range.mp haroot.1) ha'.2
    _ = _ := by simp

/-- The lcm of two retained divisors is positive and no larger than `X` in
the GPY range `R² ≤ X`. -/
theorem lcm_in_range {R X d e : ℕ} (hR : R ^ 2 ≤ X)
    (hd : d ∈ Finset.Icc 1 R) (he : e ∈ Finset.Icc 1 R) :
    0 < Nat.lcm d e ∧ Nat.lcm d e ≤ X := by
  have hd' := Finset.mem_Icc.mp hd
  have he' := Finset.mem_Icc.mp he
  have hpos : 0 < Nat.lcm d e := Nat.lcm_pos (by omega) (by omega)
  have hl := Nat.lcm_le_mul (show 0 < d by omega) (show 0 < e by omega)
  have hde : d * e ≤ R ^ 2 := by nlinarith
  exact ⟨hpos, hl.trans (hde.trans hR)⟩

/-- The prime-weighted square expands exactly into reduced root classes. -/
theorem prime_moment_root_expansion (X R h : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hR : R ^ 2 ≤ X) :
    (∑ n ∈ Finset.Ioc X (2 * X),
      Detector.theta (n + h) * (divisorWeight (Finset.Icc 1 R) w S n) ^ 2) =
      ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        (w d * w e) *
          ∑ a ∈ reducedRoots (Nat.lcm d e) S h,
            primeProgression X (Nat.lcm d e) a h := by
  classical
  rw [weighted_square_expansion]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  have hq := lcm_in_range hR hd he
  rw [dyadic_prime_sum_reduced hq.1 hq.2 S]
  rfl

/-- An exact decomposition of the prime-weighted square into its local main
term and its progression error. -/
theorem prime_moment_main_add_error (X R h : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hR : R ^ 2 ≤ X) :
    (∑ n ∈ Finset.Ioc X (2 * X),
      Detector.theta (n + h) * (divisorWeight (Finset.Icc 1 R) w S n) ^ 2) =
      (∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        (w d * w e) * rootMain X (Nat.lcm d e) h S) +
      (∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        (w d * w e) * rootError X (Nat.lcm d e) h S) := by
  classical
  rw [prime_moment_root_expansion X R h S w hR]
  simp_rw [root_sum_eq_main_add_error, mul_add, Finset.sum_add_distrib]

/-- Effective finite error bound in terms of reduced-progression discrepancies.
The hypothesis is an arbitrary family of error bounds, not BV itself. -/
theorem prime_moment_error_bound (X R h : ℕ) (S : Finset ℕ) (w E : ℕ → ℝ)
    (hR : R ^ 2 ≤ X)
    (hE : ∀ q a : ℕ, 0 < q → q ≤ R ^ 2 → a < q → Nat.Coprime (a + h) q →
      |progressionError X q a h| ≤ E q) :
    |(∑ n ∈ Finset.Ioc X (2 * X),
        Detector.theta (n + h) * (divisorWeight (Finset.Icc 1 R) w S n) ^ 2) -
      (∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        (w d * w e) * rootMain X (Nat.lcm d e) h S)| ≤
      ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        |w d * w e| * (((reducedRoots (Nat.lcm d e) S h).card : ℝ) * E (Nat.lcm d e)) := by
  classical
  rw [prime_moment_main_add_error X R h S w hR]
  rw [add_sub_cancel_left]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 R,
        |∑ e ∈ Finset.Icc 1 R,
          (w d * w e) * rootError X (Nat.lcm d e) h S| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        |(w d * w e) * rootError X (Nat.lcm d e) h S| := by
      exact Finset.sum_le_sum (fun d hd => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e he
      have hd' := Finset.mem_Icc.mp hd
      have he' := Finset.mem_Icc.mp he
      have hq : 0 < Nat.lcm d e := Nat.lcm_pos (by omega) (by omega)
      have hqR : Nat.lcm d e ≤ R ^ 2 := by
        have hl := Nat.lcm_le_mul (show 0 < d by omega) (show 0 < e by omega)
        have hde : d * e ≤ R ^ 2 := by nlinarith
        exact hl.trans hde
      have hb := rootError_bound X (Nat.lcm d e) h S (E (Nat.lcm d e))
        (fun a ha hc => hE _ a hq hqR ha hc)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-- The same effective estimate for the explicit GPY weight. -/
theorem gpy_prime_moment_error_bound (X R ell h : ℕ) (S : Finset ℕ) (E : ℕ → ℝ)
    (hR : R ^ 2 ≤ X)
    (hE : ∀ q a : ℕ, 0 < q → q ≤ R ^ 2 → a < q → Nat.Coprime (a + h) q →
      |progressionError X q a h| ≤ E q) :
    |(∑ n ∈ Finset.Ioc X (2 * X),
        Detector.theta (n + h) * (Detector.truncated R ell S n) ^ 2) -
      (∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        (gpyCoefficient R ell S d * gpyCoefficient R ell S e) *
          rootMain X (Nat.lcm d e) h S)| ≤
      ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        |gpyCoefficient R ell S d * gpyCoefficient R ell S e| *
          (((reducedRoots (Nat.lcm d e) S h).card : ℝ) * E (Nat.lcm d e)) := by
  simpa only [truncated_eq_divisorWeight] using
    prime_moment_error_bound X R h S (gpyCoefficient R ell S) E hR hE

#print axioms root_sum_eq_main_add_error
#print axioms rootError_bound
#print axioms lcm_in_range
#print axioms prime_moment_root_expansion
#print axioms prime_moment_main_add_error
#print axioms prime_moment_error_bound
#print axioms gpy_prime_moment_error_bound

end GPY.Progressions
