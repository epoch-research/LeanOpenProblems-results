import Submission.Maynard.CoprimeResidues
import Submission.GPY.PrefixHarmonic

/-!
# Uniform harmonic sum over reduced residues

For every positive modulus `W` and every cutoff `N`, the reciprocal sum over
integers coprime to `W` differs from `(φ(W)/W) log N` by at most a constant
plus `log W`.  The proof combines the uniform residue discrepancy with
finite summation by parts.  The estimate is uniform even when `W` grows.
-/

open Finset
open scoped BigOperators

namespace Maynard.CoprimeHarmonic

open Maynard.CoprimeResidues GPY.PrefixHarmonic GPY.ScaleBounds

/-- Reciprocal sum over the positive integers coprime to the wheel. -/
noncomputable def coprimeHarmonic (W N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, if Nat.Coprime W n then 1 / (n : ℝ) else 0

/-- A centered reciprocal tail starting after one complete wheel period is
uniformly bounded. -/
theorem abs_centered_reciprocal_tail_le_three {W N : ℕ} (hW : 0 < W) (hWN : W < N) :
    |∑ n ∈ Finset.Ioc W N, centeredCoprime W n / (n : ℝ)| ≤ 3 := by
  let f : ℕ → ℝ := fun n => 1 / (n : ℝ)
  let a : ℕ → ℝ := centeredCoprime W
  let P : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (n + 1), a j
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNWr : (W : ℝ) ≤ N := by exact_mod_cast hWN.le
  have hprefix (n : ℕ) : |P n| ≤ (W : ℝ) := abs_centeredCoprime_prefix_le hW (n + 1)
  have hparts : (∑ n ∈ Finset.Ioc W N, centeredCoprime W n / (n : ℝ)) =
      f N * P N - f (W + 1) * P W +
        ∑ n ∈ Finset.Ioc W (N - 1), (f n - f (n + 1)) * P n := by
    have h := Finset.sum_Ioc_by_parts f a hWN
    simp only [smul_eq_mul] at h
    have hneg : (∑ n ∈ Finset.Ioc W (N - 1), (f n - f (n + 1)) * P n) =
        -(∑ n ∈ Finset.Ioc W (N - 1), (f (n + 1) - f n) * P n) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    rw [hneg]
    convert h using 1
    · apply Finset.sum_congr rfl
      intro n hn
      dsimp [f, a]
      ring
    · simp only [P, sub_eq_add_neg]
  have hdiff0 (n : ℕ) (hn : n ∈ Finset.Ioc W (N - 1)) : 0 ≤ f n - f (n + 1) := by
    have hnpos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
    dsimp [f]
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le hnr
    push_cast
    linarith
  have htelescope : (∑ n ∈ Finset.Ioc W (N - 1), (f n - f (n + 1))) =
      f (W + 1) - f N := by
    have hset : Finset.Ioc W (N - 1) = Finset.Ico (W + 1) N := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [hset]
    calc
      _ = -(∑ n ∈ Finset.Ico (W + 1) N, (f (n + 1) - f n)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro n hn
        ring
      _ = _ := by rw [Finset.sum_Ico_sub f (by omega)]; ring
  have htail : |∑ n ∈ Finset.Ioc W (N - 1), (f n - f (n + 1)) * P n| ≤ 1 := by
    have hsum : (∑ n ∈ Finset.Ioc W (N - 1), |(f n - f (n + 1)) * P n|) ≤
        (W : ℝ) * (f (W + 1) - f N) := by
      calc
        _ ≤ ∑ n ∈ Finset.Ioc W (N - 1), (f n - f (n + 1)) * (W : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [abs_mul, abs_of_nonneg (hdiff0 n hn)]
          exact mul_le_mul_of_nonneg_left (hprefix n) (hdiff0 n hn)
        _ = (W : ℝ) * ∑ n ∈ Finset.Ioc W (N - 1), (f n - f (n + 1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n hn
          ring
        _ = _ := by rw [htelescope]
    have hbound : (W : ℝ) * (f (W + 1) - f N) ≤ 1 := by
      have hfN : 0 ≤ f N := by dsimp [f]; positivity
      have hW1 : (0 : ℝ) < (W : ℝ) + 1 := by linarith
      have hfrac : (W : ℝ) / ((W : ℝ) + 1) ≤ 1 := (div_le_one hW1).2 (by linarith)
      have hprod : 0 ≤ (W : ℝ) * f N := mul_nonneg hWr.le hfN
      have heq : (W : ℝ) * f (W + 1) = (W : ℝ) / ((W : ℝ) + 1) := by
        dsimp [f]
        push_cast
        ring
      nlinarith
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans hbound)
  have hfirst : |f N * P N| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ f N by dsimp [f]; positivity)]
    calc
      _ ≤ f N * (W : ℝ) := mul_le_mul_of_nonneg_left (hprefix N) (by dsimp [f]; positivity)
      _ = (W : ℝ) / (N : ℝ) := by dsimp [f]; ring
      _ ≤ 1 := (div_le_one hNr).2 hNWr
  have hsecond : |f (W + 1) * P W| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ f (W + 1) by dsimp [f]; positivity)]
    calc
      _ ≤ f (W + 1) * (W : ℝ) := mul_le_mul_of_nonneg_left (hprefix W) (by dsimp [f]; positivity)
      _ = (W : ℝ) / ((W : ℝ) + 1) := by dsimp [f]; push_cast; ring
      _ ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < (W : ℝ) + 1)).2 (by linarith)
  rw [hparts]
  have htri := abs_add_le (f N * P N - f (W + 1) * P W)
    (∑ n ∈ Finset.Ioc W (N - 1), (f n - f (n + 1)) * P n)
  have hsub := abs_sub (f N * P N) (f (W + 1) * P W)
  linarith

/-- A centered reciprocal sum over a cutoff at most the wheel is bounded
by the wheel's harmonic number. -/
theorem abs_centered_reciprocal_initial_le {W N : ℕ} (hW : 0 < W) (hNW : N ≤ W) :
    |∑ n ∈ Finset.Icc 1 N, centeredCoprime W n / (n : ℝ)| ≤ (harmonic W : ℝ) := by
  have hsum : (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 W, 1 / (n : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hNW)
    intro n hn hnot
    positivity
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, |centeredCoprime W n / (n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnabs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
      rw [abs_div, hnabs]
      exact div_le_div_of_nonneg_right (abs_centeredCoprime_le_one hW n) (Nat.cast_nonneg n)
    _ ≤ ∑ n ∈ Finset.Icc 1 W, 1 / (n : ℝ) := hsum
    _ = _ := by simp [harmonic_eq_sum_Icc, one_div]

/-- Uniform centered harmonic sum bound for all cutoffs. -/
theorem abs_centered_harmonic_le {W : ℕ} (hW : 0 < W) (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, centeredCoprime W n / (n : ℝ)| ≤ (harmonic W : ℝ) + 3 := by
  by_cases hNW : N ≤ W
  · have h := abs_centered_reciprocal_initial_le hW hNW
    linarith
  · have hWN : W < N := Nat.lt_of_not_ge hNW
    have hsplit : (∑ n ∈ Finset.Icc 1 N, centeredCoprime W n / (n : ℝ)) =
        (∑ n ∈ Finset.Icc 1 W, centeredCoprime W n / (n : ℝ)) +
          ∑ n ∈ Finset.Ioc W N, centeredCoprime W n / (n : ℝ) := by
      have h := Finset.sum_Ico_consecutive (fun n : ℕ => centeredCoprime W n / (n : ℝ))
        (show 1 ≤ W + 1 by omega) (show W + 1 ≤ N + 1 by omega)
      have hset1 : Finset.Ico 1 (W + 1) = Finset.Icc 1 W := by ext n; simp
      have hset2 : Finset.Ico (W + 1) (N + 1) = Finset.Ioc W N := by ext n; simp
      have hset3 : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by ext n; simp
      rw [hset1, hset2, hset3] at h
      exact h.symm
    rw [hsplit]
    have htri := abs_add_le (∑ n ∈ Finset.Icc 1 W, centeredCoprime W n / (n : ℝ))
      (∑ n ∈ Finset.Ioc W N, centeredCoprime W n / (n : ℝ))
    have ha := abs_centered_reciprocal_initial_le hW (le_refl W)
    have hb := abs_centered_reciprocal_tail_le_three hW hWN
    linarith

/-- Exact expression of the centered harmonic sum. -/
theorem centered_harmonic_eq (W N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, centeredCoprime W n / (n : ℝ)) =
      coprimeHarmonic W N - (W.totient : ℝ) / (W : ℝ) * (harmonic N : ℝ) := by
  unfold centeredCoprime coprimeHarmonic
  have hpoint (n : ℕ) : ((if Nat.Coprime W n then (1 : ℝ) else 0) -
      (W.totient : ℝ) / (W : ℝ)) / (n : ℝ) =
      (if Nat.Coprime W n then 1 / (n : ℝ) else 0) -
        (W.totient : ℝ) / (W : ℝ) * (1 / (n : ℝ)) := by
    split_ifs <;> simp <;> ring
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [harmonic_eq_sum_Icc, one_div]

/-- Uniform `O(1+log W)` error for the coprime reciprocal sum. -/
theorem coprimeHarmonic_sub_log_le {W : ℕ} (hW : 0 < W) (N : ℕ) :
    |coprimeHarmonic W N - (W.totient : ℝ) / (W : ℝ) * Real.log (N : ℝ)| ≤
      5 + Real.log (W : ℝ) := by
  have hcenter := abs_centered_harmonic_le hW N
  rw [centered_harmonic_eq] at hcenter
  have hρ := wheel_density_bounds hW
  have hharmlower : Real.log (N : ℝ) ≤ (harmonic N : ℝ) := by
    simpa using log_le_harmonic_floor (N : ℝ) (Nat.cast_nonneg N)
  have hharmupper := harmonic_le_one_add_log N
  have hsmall : |(W.totient : ℝ) / (W : ℝ) *
      ((harmonic N : ℝ) - Real.log (N : ℝ))| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hρ.1 (sub_nonneg.mpr hharmlower))]
    nlinarith
  have htri := abs_add_le (coprimeHarmonic W N - (W.totient : ℝ) / (W : ℝ) * (harmonic N : ℝ))
    ((W.totient : ℝ) / (W : ℝ) * ((harmonic N : ℝ) - Real.log (N : ℝ)))
  have hWupper := harmonic_le_one_add_log W
  have heq : coprimeHarmonic W N - (W.totient : ℝ) / (W : ℝ) * Real.log (N : ℝ) =
      (coprimeHarmonic W N - (W.totient : ℝ) / (W : ℝ) * (harmonic N : ℝ)) +
        ((W.totient : ℝ) / (W : ℝ) * ((harmonic N : ℝ) - Real.log (N : ℝ))) := by ring
  rw [heq]
  linarith

#print axioms abs_centered_reciprocal_tail_le_three
#print axioms abs_centered_harmonic_le
#print axioms centered_harmonic_eq
#print axioms coprimeHarmonic_sub_log_le

end Maynard.CoprimeHarmonic
