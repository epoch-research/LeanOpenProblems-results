import Mathlib
import FormalConjecturesForMathlib.NumberTheory.PrimeGap

/-!
# The finite GPY detector

This file contains no analytic number theory hypotheses.  It defines the
specific Goldston–Pintz–Yıldırım weights and proves that positivity of their
weighted first moment produces a *consecutive* prime gap of the required
length.  In particular, it does not mistake two arbitrary primes for a
consecutive pair.

Positivity for arbitrarily short logarithmic windows is established
separately using the combined high-smoothing weights and the verified
distribution results.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace GPY.Detector

/-- The prime-restricted von Mangoldt weight used in GPY (called θ there). -/
noncomputable def theta (m : ℕ) : ℝ :=
  if m.Prime then Real.log (m : ℝ) else 0

/-- Sum of prime logarithms in the interval `(n,n+H]`. -/
noncomputable def windowTheta (n H : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 H, theta (n + h)

/-- The product of the shifts in the tuple. -/
def tupleProduct (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ h ∈ S, (n + h)

/-- GPY's truncated generalized von Mangoldt divisor sum. -/
noncomputable def truncated (R ell : ℕ) (S : Finset ℕ) (n : ℕ) : ℝ :=
  (1 / ((S.card + ell).factorial : ℝ)) *
    ∑ d ∈ (Finset.Icc 1 R).filter (fun d => d ∣ tupleProduct S n),
      (μ d : ℝ) * Real.log ((R : ℝ) / (d : ℝ)) ^ (S.card + ell)

/-- Average over distinct `k`-subsets, in place of ordered tuples.  Ordered
`k`-tuples differ by a positive factor `k!`, so positivity is unchanged. -/
noncomputable def aggregateWeight (R H k ell n : ℕ) : ℝ :=
  ∑ S ∈ (Finset.Icc 1 H).powersetCard k, (truncated R ell S n) ^ 2

/-- The weighted GPY first moment on `(X,2X]`. -/
noncomputable def firstMoment (X H : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc X (2 * X),
    (windowTheta n H - Real.log (3 * (X : ℝ))) * w n

/-- Concrete GPY first moment (sum of squares over tuples). -/
noncomputable def gpyMoment (X H R k ell : ℕ) : ℝ :=
  firstMoment X H (aggregateWeight R H k ell)

theorem aggregateWeight_nonneg (R H k ell n : ℕ) :
    0 ≤ aggregateWeight R H k ell n := by
  classical
  unfold aggregateWeight
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- A prime-log sum exceeding a uniform upper bound for each individual prime
logarithm must contain at least two distinct prime positions. -/
theorem two_prime_shifts_of_theta_gt {X H n : ℕ}
    (hn : n ≤ 2 * X) (hH : H ≤ X)
    (hlarge : Real.log (3 * (X : ℝ)) < windowTheta n H) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ H ∧ (n + i).Prime ∧ (n + j).Prime := by
  classical
  let A := (Finset.Icc 1 H).filter (fun h => (n + h).Prime)
  let L : ℝ := Real.log (3 * (X : ℝ))
  have hL : 0 ≤ L := by
    dsimp [L]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_natCast_nonneg (3 * X)
  have hsum : windowTheta n H = ∑ h ∈ A, Real.log (n + h : ℕ) := by
    simp [windowTheta, theta, A, Finset.sum_filter]
  have hterm : ∀ h ∈ A, Real.log (n + h : ℕ) ≤ L := by
    intro h hh
    have hm := Finset.mem_filter.mp hh
    have hrange := Finset.mem_Icc.mp hm.1
    have hle : n + h ≤ 3 * X := by omega
    have hpos : (0 : ℝ) < (n + h : ℕ) := by exact_mod_cast hm.2.pos
    dsimp [L]
    apply Real.log_le_log hpos
    exact_mod_cast hle
  have hupper : windowTheta n H ≤ (A.card : ℝ) * L := by
    rw [hsum]
    calc
      _ ≤ ∑ _h ∈ A, L := Finset.sum_le_sum hterm
      _ = (A.card : ℝ) * L := by simp
  have hcard : 1 < A.card := by
    by_contra hc
    have hc' : A.card ≤ 1 := by omega
    have hcR : (A.card : ℝ) ≤ 1 := by exact_mod_cast hc'
    have hle := mul_le_mul_of_nonneg_right hcR hL
    dsimp [L] at hupper hle
    linarith
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  have hi' := Finset.mem_filter.mp hi
  have hj' := Finset.mem_filter.mp hj
  have hir := Finset.mem_Icc.mp hi'.1
  have hjr := Finset.mem_Icc.mp hj'.1
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · exact ⟨i, j, hir.1, hij', hjr.2, hi'.2, hj'.2⟩
  · exact ⟨j, i, hjr.1, hji', hir.2, hj'.2, hi'.2⟩

/-- From two primes, take the first prime and its immediate successor. -/
theorem consecutive_gap_le_of_prime_pair {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ∃ m : ℕ, Nat.nth Nat.Prime m = p ∧ primeGap m ≤ q - p := by
  let m := Nat.count Nat.Prime p
  have hpm : Nat.nth Nat.Prime m = p := Nat.nth_count hp
  have hnext : Nat.nth Nat.Prime (m + 1) ≤ q := by
    by_contra h
    have hqnext : q < Nat.nth Nat.Prime (m + 1) := by omega
    have hqp : q ≤ Nat.nth Nat.Prime m := Nat.le_nth_of_lt_nth_succ hqnext hq
    omega
  refine ⟨m, hpm, ?_⟩
  dsimp [primeGap]
  omega

/-- Positivity of any nonnegative-weight first moment detects an actual
consecutive prime gap beginning after `X`, of size at most `H`. -/
theorem positive_firstMoment_has_consecutive_gap {X H : ℕ} {w : ℕ → ℝ}
    (hH : H ≤ X)
    (hw : ∀ n ∈ Finset.Ioc X (2 * X), 0 ≤ w n)
    (hpos : 0 < firstMoment X H w) :
    ∃ m : ℕ, X < Nat.nth Nat.Prime m ∧ primeGap m ≤ H := by
  classical
  have hn : ∃ n ∈ Finset.Ioc X (2 * X),
      0 < (windowTheta n H - Real.log (3 * (X : ℝ))) * w n := by
    by_contra h
    push Not at h
    have hs : firstMoment X H w ≤ 0 := by
      unfold firstMoment
      exact Finset.sum_nonpos (fun n hn => h n hn)
    linarith
  obtain ⟨n, hn, hnpos⟩ := hn
  have hnI := Finset.mem_Ioc.mp hn
  have hwpos := hw n hn
  have hlarge : Real.log (3 * (X : ℝ)) < windowTheta n H := by
    by_contra h
    have hnonpos : windowTheta n H - Real.log (3 * (X : ℝ)) ≤ 0 := by linarith
    have hprod := mul_nonpos_of_nonpos_of_nonneg hnonpos hwpos
    linarith
  obtain ⟨i, j, hi, hij, hj, hpi, hpj⟩ :=
    two_prime_shifts_of_theta_gt hnI.2 hH hlarge
  have hpq : n + i < n + j := by omega
  obtain ⟨m, hpm, hgap⟩ := consecutive_gap_le_of_prime_pair hpi hpj hpq
  refine ⟨m, ?_, ?_⟩
  · rw [hpm]
    omega
  · have hdiff : n + j - (n + i) ≤ H := by omega
    exact hgap.trans hdiff

/-- The conclusion of the finite detector for the concrete GPY weight. -/
theorem positive_gpyMoment_has_consecutive_gap {X H R k ell : ℕ}
    (hH : H ≤ X) (hpos : 0 < gpyMoment X H R k ell) :
    ∃ m : ℕ, X < Nat.nth Nat.Prime m ∧ primeGap m ≤ H := by
  apply positive_firstMoment_has_consecutive_gap hH _ hpos
  intro n _
  exact aggregateWeight_nonneg R H k ell n

#print axioms aggregateWeight_nonneg
#print axioms two_prime_shifts_of_theta_gt
#print axioms consecutive_gap_le_of_prime_pair
#print axioms positive_firstMoment_has_consecutive_gap
#print axioms positive_gpyMoment_has_consecutive_gap

end GPY.Detector
