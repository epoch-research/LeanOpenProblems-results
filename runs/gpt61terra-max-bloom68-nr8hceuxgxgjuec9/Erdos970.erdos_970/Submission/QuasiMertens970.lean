import Submission.QuasiSieve970

/-!
# Uniform Mertens estimates for the truncated Jacobsthal sieve

The primes dividing an admissible modulus have total reciprocal mass at most
`log log (k+2) + O(1)`, uniformly even when the primes themselves are huge.
Consequently a positive weighted Euler product is polynomial in `log k`.
-/

open Finset
open scoped BigOperators
open Erdos970Mertens Erdos970MertensSieve

namespace Erdos970Quasi

/-- A dyadic proxy for `log(k+2)`, always at least two. -/
def logScale (k : ℕ) : ℕ := Nat.log 2 (k + 2) + 2

lemma logScale_ge_two (k : ℕ) : 2 ≤ logScale k := by
  simp [logScale]

/-- Bounded-error Mertens, with all but one unit of very large primes removed
using only the cardinality hypothesis. -/
theorem reciprocalMass_mertens :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → P.card ≤ k →
      reciprocalMass P ≤ Real.log (Real.log ((k : ℝ) + 2)) + C := by
  classical
  obtain ⟨D, hDpos, hD⟩ := prime_reciprocal_mertens
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 2 + |Real.log (Real.log 2)| + D / Real.log 2
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro k P hP hcard
  let R := P.filter (fun p ↦ 2 < p)
  let T := P.filter (fun p ↦ ¬ 2 < p)
  have hR : ∀ p ∈ R, p.Prime := fun p hp ↦ hP p (Finset.mem_filter.mp hp).1
  have hRcard : R.card ≤ k := (Finset.card_filter_le P _).trans hcard
  have hlo : ∀ p ∈ R, 2 < p := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hbound := arbitrary_tail_mertens R hR k 2 (k+2) hRcard (by omega)
    (by omega) hlo D (hD 2 (k+2) (by omega) (by omega))
  have hsmall : (∑ p ∈ T, (p : ℝ)⁻¹) ≤ 1 := by
    have hsub : T ⊆ ({2} : Finset ℕ) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hprime := hP p hp'.1
      have hp2 := hprime.two_le
      have heq : p = 2 := by omega
      simp [heq]
    calc
      _ ≤ ∑ p ∈ ({2} : Finset ℕ), (p : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro p hp hn; positivity)
      _ ≤ 1 := by norm_num
  have hfrac : (k : ℝ) / (k+2 : ℕ) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    norm_cast
    omega
  have hdecomp := Finset.sum_filter_add_sum_filter_not P (fun p ↦ 2 < p)
    (fun p : ℕ ↦ (p : ℝ)⁻¹)
  change (∑ p ∈ R, (p : ℝ)⁻¹) + (∑ p ∈ T, (p : ℝ)⁻¹) = reciprocalMass P at hdecomp
  have habs : -Real.log (Real.log 2) ≤ |Real.log (Real.log 2)| := neg_le_abs _
  dsimp [C]
  push_cast at hbound hfrac
  linarith

/-- The same Mertens estimate at the customary cutoff `k+1`, for `k>0`. -/
theorem reciprocalMass_loglog :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → P.card ≤ k →
      reciprocalMass P ≤ Real.log (Real.log ((k : ℝ) + 1)) + C := by
  obtain ⟨C, hC, hmass⟩ := reciprocalMass_mertens
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C + Real.log 2 + 1, by linarith, ?_⟩
  intro k hk P hP hcard
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hL : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
  have hL2 : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
  have hbase : (k : ℝ) + 2 ≤ ((k : ℝ) + 1)^2 := by nlinarith
  have hlog : Real.log ((k : ℝ) + 2) ≤ 2 * Real.log ((k : ℝ) + 1) := by
    have h := Real.log_le_log (show (0 : ℝ) < (k : ℝ) + 2 by positivity) hbase
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    exact h
  have hloglog := Real.log_le_log hL2 hlog
  rw [Real.log_mul (by norm_num) (ne_of_gt hL)] at hloglog
  have h := hmass k P hP hcard
  linarith

/-- Consequently every admissible prime set has Euler density at least a
constant divided by the square of `log(k+1)`. -/
theorem realDensity_log_square :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → P.card ≤ k →
      c / (Real.log ((k : ℝ) + 1))^2 ≤ realDensity P := by
  obtain ⟨C, hC, hmass⟩ := reciprocalMass_loglog
  refine ⟨Real.exp (-2 * C), Real.exp_pos _, ?_⟩
  intro k hk P hP hcard
  let L : ℝ := Real.log ((k : ℝ)+1)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hL : 0 < L := Real.log_pos (by linarith)
  have hmass' : reciprocalMass P ≤ Real.log L + C := hmass k hk P hP hcard
  have heq : Real.exp (-2 * (Real.log L + C)) = Real.exp (-2*C) / L^2 := by
    have harg : -2 * (Real.log L + C) = -(2 * Real.log L) + (-2*C) := by ring
    rw [harg, Real.exp_add, Real.exp_neg]
    have hpow : Real.exp (2 * Real.log L) = L^2 := by
      have h := Real.exp_nat_mul (Real.log L) 2
      norm_num only [Nat.cast_ofNat] at h
      rw [Real.exp_log hL] at h
      exact h
    rw [hpow]
    simp only [div_eq_mul_inv, mul_comm]
  calc
    Real.exp (-2*C) / L^2 = Real.exp (-2 * (Real.log L + C)) := heq.symm
    _ ≤ Real.exp (-2 * reciprocalMass P) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ realDensity P := realDensity_ge_exp_neg_two P hP

/-- The dyadic proxy is larger than the natural logarithm of the argument. -/
lemma log_le_logScale (k : ℕ) :
    Real.log ((k : ℝ) + 2) ≤ (logScale k : ℝ) := by
  let n := Nat.log 2 (k+2)
  have hnat : k+2 ≤ 2^(n+1) := by
    simpa [n] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+2)).le
  have hreal : (k : ℝ) + 2 ≤ (2 : ℝ)^(n+1) := by exact_mod_cast hnat
  have hlog := Real.log_le_log (show (0 : ℝ) < (k : ℝ)+2 by positivity) hreal
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  rw [Real.log_pow] at hlog
  have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hm := mul_le_mul_of_nonneg_left hlog2 hn0
  change Real.log ((k : ℝ) + 2) ≤ ((n + 2 : ℕ) : ℝ)
  push_cast at *
  linarith

/-- Uniform polynomial bound for the positive Euler product. -/
theorem weightedProduct_mertens :
    ∃ B : ℕ, 0 < B ∧ ∀ k : ℕ, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → P.card ≤ k →
      weightedProduct P ≤ (logScale k : ℝ)^B := by
  obtain ⟨C, hC, hmass⟩ := reciprocalMass_mertens
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨B, hB⟩ := exists_nat_gt (2 * C / Real.log 2 + 2)
  have hB2 : (2 : ℝ) < B := by
    have : 0 ≤ 2 * C / Real.log 2 := by positivity
    linarith
  have hBpos : 0 < B := by exact_mod_cast (show (0 : ℝ) < B by linarith)
  have hBC : 2 * C + 2 * Real.log 2 < (B : ℝ) * Real.log 2 := by
    have h : 2 * C / Real.log 2 < (B : ℝ) - 2 := by linarith
    have hh := (div_lt_iff₀ hlog2).mp h
    nlinarith
  refine ⟨B, hBpos, ?_⟩
  intro k P hP hk
  let v : ℝ := logScale k
  have hv2 : (2 : ℝ) ≤ v := by
    change (2 : ℝ) ≤ (logScale k : ℝ)
    exact_mod_cast logScale_ge_two k
  have hv0 : 0 < v := by linarith
  have hlogv : Real.log 2 ≤ Real.log v := Real.log_le_log (by norm_num) hv2
  have hlogb : 0 < Real.log ((k : ℝ)+2) := Real.log_pos (by
    have : (0 : ℝ) ≤ (k : ℝ) := by positivity
    linarith)
  have hloglog : Real.log (Real.log ((k : ℝ)+2)) ≤ Real.log v :=
    Real.log_le_log hlogb (log_le_logScale k)
  have hm := hmass k P hP hk
  have harg : 2 * reciprocalMass P ≤ (B : ℝ) * Real.log v := by
    have hdiff : 0 ≤ ((B : ℝ) - 2) * (Real.log v - Real.log 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  calc
    weightedProduct P ≤ Real.exp (2 * reciprocalMass P) := weightedProduct_le_exp P
    _ ≤ Real.exp ((B : ℝ) * Real.log v) := Real.exp_le_exp.mpr harg
    _ = (logScale k : ℝ)^B := by rw [Real.exp_nat_mul, Real.exp_log hv0]

end Erdos970Quasi
