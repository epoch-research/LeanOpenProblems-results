import Mathlib

/-!
Finite arithmetic checks for the partial results in
`/workspace/Erdos672_density_split_report.md`.

These are not a proof of the full Diophantine statement, of the sieve
asymptotics, of the LRAT-to-AP bridge, or of the analytic/external inputs.
All proofs below are kernel checked without `native_decide` or `sorry`.
-/

namespace Erdos672DensitySplitChecks


/-- A four-term AP among indices in a twelve-position block. -/
def HasAP4InTwelve (s : Finset ℕ) : Prop :=
  ∃ a ∈ Finset.range 12, ∃ r ∈ Finset.Icc 1 3,
    a+3*r < 12 ∧ a ∈ s ∧ a+r ∈ s ∧ a+2*r ∈ s ∧ a+3*r ∈ s

instance (s : Finset ℕ) : Decidable (HasAP4InTwelve s) := by
  unfold HasAP4InTwelve
  infer_instance

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Every subset of twelve positions with at least nine elements has a
    four-term AP.  This is a complete finite check, not an asymptotic test. -/
theorem twelve_term_four_ap :
    ∀ s ∈ (Finset.range 12).powerset, 9 ≤ s.card → HasAP4InTwelve s := by
  decide

/-- Numerical margin for the purely kernel-checked 12-mask consequence. -/
theorem twelve_term_rational_margin :
    (2:ℚ)*(1001/1000)*(1/64)*(1+3/128)+1/10000 < 1/30 := by
  norm_num

/-- Candidate indices `j` with `1 ≤ j ≤ (p-1)/2` whose `1+2jp`
    survives the elementary `3,5,7` sieve. -/
def candCount (p : ℕ) : ℕ :=
  ((Finset.range ((p-1)/2)).filter
    (fun t => Nat.Coprime (1 + 2*(t+1)*p) 105)).card

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Exact finite remainder of the prime-length squarefree split-prime proof. -/
theorem finite_prime_sieve :
    ∀ p ∈ Finset.range 340, Nat.Prime p → 17 ≤ p →
      4 * candCount p ≤ p-2 := by
  decide

/-- Linear comparison covering all lengths `p ≥ 340` after inclusion-exclusion. -/
theorem sieve_margin (p : ℕ) (hp : 340 ≤ p) :
    32*(p-1) + 980 ≤ 35*(p-2) := by
  omega

/-- Product of the primes `1 mod p` not exceeding a chosen bound. -/
def splitProduct (p b : ℕ) : ℕ :=
  ∏ q ∈ (Finset.range (b+1)).filter (fun q => q.Prime ∧ q % p = 1), q

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_split_products :
    splitProduct 5 25 = 11 ∧
    splitProduct 7 49 = 1247 ∧
    splitProduct 11 121 = 137149 ∧
    splitProduct 13 169 = 86114029 := by
  decide

/-- These compare the upper bound for a squarefree split part with the
    prime-length lower bound. -/
theorem small_prime_length_comparisons :
    (10 : ℕ)*11^2 < 7^5 ∧
    22*1247^2 < 13^7 ∧
    60*137149^2 < 29^11 ∧
    86*86114029^2 < 37^13 := by
  norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_double_length_products :
    splitProduct 7 18 = 1 ∧
    splitProduct 11 36 = 23 ∧
    splitProduct 13 46 = 1 := by
  decide

theorem small_double_length_sqrt_ranges :
    (18 : ℕ)^2 ≤ 7^3 ∧ 7^3 < 19^2 ∧
    36^2 ≤ 11^3 ∧ 11^3 < 37^2 ∧
    46^2 ≤ 13^3 ∧ 13^3 < 47^2 := by
  norm_num

theorem small_double_length_comparisons :
    (7 : ℕ)^4 < 14^7 ∧
    11^4*23^4 < 22^11 ∧
    13^4 < 26^13 := by
  norm_num

/-- Numerics used in the all-exponent `2^192` tail bound. -/
theorem all_exponents_rational_margin :
    (2:ℚ)*(1001/1000)*(1/128)*(1+3/256)+1/10000 < 1/62 := by
  norm_num

/-- Numerics used in the odd-exponent `2^1500` square-root bound. -/
theorem odd_exponent_rational_margins :
    (2:ℚ)*(1001/1000)*(1/1000)*(1+3/2000) < 1/490 ∧
    (1:ℚ)/490+2/10000 < 1/400 ∧
    (17:ℚ)/24-347/500-1/400 = 71/6000 ∧
    (71:ℚ)/6000 > 1/100 := by
  norm_num

/-- Margin for the elementary no-split-prime/large-exponent dichotomy. -/
theorem no_split_rational_margin :
    (1:ℚ)-347/500-259259/16384000-5/32768-1/100000 > 29/100 := by
  norm_num

/-- A finite positive Taylor sum proves `log 2 < 347/500` on paper. -/
theorem exponential_taylor_margin :
    (1:ℚ)+(347/500)+(347/500)^2/2+(347/500)^3/6+
      (347/500)^4/24 > 2 := by
  norm_num

/-- Algebra used in the analytic split-prime exponent bound. -/
theorem brun_titchmarsh_margin (x : ℝ) (hx : 100 ≤ x) :
    16*x^2 < 17*(x-4)*(x-1) := by
  have hprod : 0 ≤ x*(x-100) := mul_nonneg (by linarith) (by linarith)
  nlinarith

#print axioms twelve_term_four_ap
#print axioms twelve_term_rational_margin
#print axioms finite_prime_sieve
#print axioms sieve_margin
#print axioms small_split_products
#print axioms small_prime_length_comparisons
#print axioms small_double_length_products
#print axioms small_double_length_sqrt_ranges
#print axioms small_double_length_comparisons
#print axioms all_exponents_rational_margin
#print axioms odd_exponent_rational_margins
#print axioms no_split_rational_margin
#print axioms exponential_taylor_margin
#print axioms brun_titchmarsh_margin

end Erdos672DensitySplitChecks
