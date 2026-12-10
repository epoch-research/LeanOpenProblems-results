import Submission.PrimeAlphabet
import Submission.ReciprocalSum

/-!
# Dense eligible alphabets from large exact fibres

Rankin's bound and the uniform sparse reciprocal-sum estimate force a dense
initial segment above `(log x)^K` whenever an exact Carmichael fibre is large.
The threshold in `x` is uniform over all positive labels `M`.

The final theorem is conditional on the logarithmic counting limit. No prime
counting hypothesis or unconditional counting asymptotic is assumed or proved.
-/

namespace CarmichaelDenseAlphabet

open Filter
open CarmichaelPrimeAlphabet
open scoped BigOperators Topology

/-- The strict reciprocal-sum saving gives a strict upper bound on the fibre.
The positive Rankin exponent is `1 - η/2`; exponentiation preserves the strict
saving, and the final exponent is exactly `1 - η/4`. -/
theorem F_lt_rpow_of_sum_lt {x η : ℝ} {M : ℕ}
    (hx : 1 ≤ x) (hη1 : η < 1) (hM : 0 < M)
    (hsum : (∑ p ∈ E M, (p : ℝ) ^ (-(1 - η / 2))) <
      (η / 4) * Real.log x) :
    CarmichaelFibres.F x M < x ^ (1 - η / 4) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  calc
    CarmichaelFibres.F x M ≤
        x ^ (1 - η / 2) * Real.exp (∑ p ∈ E M, (p : ℝ) ^ (-(1 - η / 2))) :=
      F_le_rankin_exp hx (by linarith) hM
    _ < x ^ (1 - η / 2) * Real.exp ((η / 4) * Real.log x) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hsum) (Real.rpow_pos_of_pos hx0 _)
    _ = x ^ (1 - η / 4) := by
      rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0, ← Real.exp_add]
      congr 1
      ring

/-- A large exact fibre forces a strict density witness above `(log x)^K`.
The eventual cutoff depends only on `η` and `K`, not on the positive label. -/
theorem eventually_dense_of_large_fibre {η K : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hK : 0 < K) (hKη : K * (η / 2) < 1) :
    ∀ᶠ x : ℝ in atTop, ∀ M : ℕ, 0 < M →
      x ^ (1 - η / 4) ≤ CarmichaelFibres.F x M →
      ∃ w : ℝ, (Real.log x) ^ K ≤ w ∧
        w ^ (1 - η) <
          (((E M).filter (fun p : ℕ =>
            (Real.log x) ^ K < (p : ℝ) ∧ (p : ℝ) ≤ w)).card : ℝ) := by
  classical
  have hsmall := ReciprocalSum.eventually_sum_rpow_div_log_lt
    hη0 hη1 hK hKη (show 0 < η / 4 by positivity)
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with x hsmallx hx
  intro M hM hF
  by_contra hdense
  have hcount : ∀ w : ℝ, (Real.log x) ^ K ≤ w →
      (((E M).filter (fun p : ℕ =>
        (Real.log x) ^ K < (p : ℝ) ∧ (p : ℝ) ≤ w)).card : ℝ) ≤ w ^ (1 - η) := by
    intro w hw
    exact le_of_not_gt (fun hlt => hdense ⟨w, hw, hlt⟩)
  have hdiv := hsmallx (E M)
    (fun p hp => (prime_of_mem_E hp).one_le) hcount
  have hsum := (div_lt_iff₀ (Real.log_pos hx)).mp hdiv
  exact (not_lt_of_ge hF) (F_lt_rpow_of_sum_lt hx.le hη1 hM hsum)

/-- Conditional consequence of the counting limit: eventually a positive
label at most `x` has the displayed strict dense-alphabet witness. The fibre
reduction is used with `ε = η/4`, which is already less than `1`. -/
theorem eventually_dense_of_count_limit {η K : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hK : 0 < K) (hKη : K * (η / 2) < 1)
    (hlimit : Tendsto (fun x : ℝ =>
      Real.log (CarmichaelCounting.count x) / Real.log x) atTop (𝓝 1)) :
    ∀ᶠ x : ℝ in atTop, ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ x ∧
      ∃ w : ℝ, (Real.log x) ^ K ≤ w ∧
        w ^ (1 - η) <
          (((E M).filter (fun p : ℕ =>
            (Real.log x) ^ K < (p : ℝ) ∧ (p : ℝ) ≤ w)).card : ℝ) := by
  have hfibres := (CarmichaelFibres.count_limit_iff_eventually_large_fibre.mp hlimit)
    (η / 4) (by positivity)
  filter_upwards [eventually_dense_of_large_fibre hη0 hη1 hK hKη,
    hfibres, eventually_ge_atTop (1 : ℝ)] with x hdense hfibre hx
  obtain ⟨M, hMbound, hF⟩ := hfibre
  have hMpos : 0 < M := by
    by_contra hM
    have hMzero : M = 0 := Nat.eq_zero_of_not_pos hM
    rw [hMzero, CarmichaelFibres.F_zero] at hF
    exact (not_le_of_gt (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)) hF
  have hMx : (M : ℝ) ≤ x := by
    calc
      (M : ℝ) ≤ x ^ (η / 4) := hMbound
      _ ≤ x := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hx (show η / 4 ≤ 1 by linarith)
  exact ⟨M, hMpos, hMx, hdense M hMpos hF⟩

end CarmichaelDenseAlphabet
