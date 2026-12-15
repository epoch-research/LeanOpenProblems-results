import Submission.Erdos672Reciprocal
import Submission.Erdos672CubicApplications
import Submission.Erdos672PrimeRows

/-!
# Reciprocal tests used in the harmonic-center obstruction

These are kernel-checked algebraic cores only. They do not formalize the
prime-row covering, compactness argument, prime estimates, Roth/Szemeredi,
or the all-exponent Erdős 672 conjecture. In particular, the odd-exponent
case beyond multiples of three still needs an external no-three-powers input.
-/

namespace Erdos672HarmonicCenterCore

open scoped BigOperators
open Erdos672PrimeRows

private lemma zmod_one_ne_zero {l : ℕ} (hl : 2 ≤ l) : (1:ZMod l) ≠ 0 := by
  intro hz
  have hd : l ∣ 1 := (ZMod.natCast_eq_zero_iff 1 l).mp (by simpa using hz)
  have hle : l ≤ 1 := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega

private lemma row_one_at_gap {p k l j i : ℕ} (hp : p.Prime)
    (hdist : Nat.dist i j = p) : distanceRow p k l j i = 1 := by
  have hne : i ≠ j := by
    intro h
    subst i
    simp at hdist
    have hp2 := hp.two_le
    omega
  simp [distanceRow, hne, hdist, padicValNat.self hp.one_lt]

/-- Every balanced distance row is nonzero when two complete residue
blocks fit in the interval. This is true for arbitrary exponent `l > 1`. -/
theorem centered_row_nonzero {p k l j : ℕ} (hp : p.Prime)
    (hl : 2 ≤ l) (hk : 2*p ≤ k) (hj : j < k) :
    ∃ i < k, distanceRow p k l j i ≠ 0 := by
  have hp2 := hp.two_le
  have hone := zmod_one_ne_zero hl
  by_cases hright : j+p < k
  · refine ⟨j+p, hright, ?_⟩
    have hdist : Nat.dist (j+p) j = p := by
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]
      omega
    rw [row_one_at_gap hp hdist]
    exact hone
  · have hpj : p ≤ j := by omega
    refine ⟨j-p, by omega, ?_⟩
    have hdist : Nat.dist (j-p) j = p := by
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    rw [row_one_at_gap hp hdist]
    exact hone

/-- For a primitive perfect-power AP, activity and nondivisibility of the
step are exactly equivalent at every prime `p ≤ k/2`. -/
theorem activity_iff_step_unit {n d k l q p : ℕ}
    (hn : 0 < n) (hcop : n.Coprime d) (hp : p.Prime)
    (hl : 2 ≤ l) (hk : 2*p ≤ k)
    (hprod : (∏ i ∈ Finset.range k, (n+i*d)) = q^l) :
    (∃ i < k, valuationRow p n d l i ≠ 0) ↔ ¬p ∣ d := by
  constructor
  · rintro ⟨i,hi,hne⟩ hpd
    apply hne
    simp [valuationRow, valuation_eq_zero_of_prime_dvd_step hcop hp hpd i]
  · intro hpd
    have hk0 : 0 < k := by have hh := hp.two_le; omega
    obtain ⟨j,hj,_,hrow⟩ := prime_row_exists_center_of_power hn hk0 hp hpd hprod
    obtain ⟨i,hi,hne⟩ := centered_row_nonzero hp hl hk hj
    exact ⟨i,hi,(hrow i hi).symm ▸ hne⟩


private lemma dvd_dist_iff_modEq (p a b : ℕ) :
    p ∣ Nat.dist a b ↔ a ≡ b [MOD p] := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h]
    constructor
    · intro hd
      exact ((Nat.modEq_iff_dvd' h).mpr hd).symm
    · intro hm
      exact (Nat.modEq_iff_dvd' h).mp hm.symm

/-- Two reference rows disagree when two residue blocks fit and the prime
    does not divide the distance between the two centers. This statement is
    about row vectors, not uniqueness of labels for an actual valuation row. -/
theorem distance_rows_differ_of_prime_not_dividing_gap
    {p k l c c' : ℕ} (hp : p.Prime) (hl : 2 ≤ l) (hk : 2*p ≤ k)
    (hc : c < k) (hdelta : ¬p ∣ Nat.dist c c') :
    ∃ i < k, distanceRow p k l c i ≠ distanceRow p k l c' i := by
  obtain ⟨i,hi,hdist⟩ : ∃ i < k, Nat.dist i c = p := by
    by_cases hright : c+p < k
    · refine ⟨c+p, hright, ?_⟩
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]
      omega
    · have hpc : p ≤ c := by have := hp.two_le; omega
      refine ⟨c-p, by omega, ?_⟩
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
  have hmod_ic : i ≡ c [MOD p] :=
    (dvd_dist_iff_modEq p i c).mp (by rw [hdist])
  have hnot : ¬p ∣ Nat.dist i c' := by
    intro hdiv
    have hmod_ic' : i ≡ c' [MOD p] := (dvd_dist_iff_modEq p i c').mp hdiv
    have hmod_cc' : c ≡ c' [MOD p] := hmod_ic.symm.trans hmod_ic'
    exact hdelta ((dvd_dist_iff_modEq p c c').mpr hmod_cc')
  have hi_ne_c' : i ≠ c' := by
    intro h
    subst i
    simp at hnot
  have hzero : distanceRow p k l c' i = 0 := by
    simp [distanceRow, hi_ne_c', padicValNat.eq_zero_of_not_dvd hnot]
  refine ⟨i,hi,?_⟩
  rw [row_one_at_gap hp hdist,hzero]
  exact zmod_one_ne_zero hl

/-- Reciprocals of 385,165,105,77 form an AP, and a nonconstant AP of
four rational squares is impossible. The common base must therefore be zero. -/
theorem four_odd_reciprocal_base_zero (n d a b c e : ℚ)
    (h385 : n + 385*d = 385*a^2)
    (h165 : n + 165*d = 165*b^2)
    (h105 : n + 105*d = 105*c^2)
    (h77 : n + 77*d = 77*e^2) : n=0 := by
  have h1 : a^2+c^2=2*b^2 := by nlinarith [h385,h165,h105]
  have h2 : b^2+e^2=2*c^2 := by nlinarith [h165,h105,h77]
  have hs := ConcordantDescent.fermat_four_squares_rat a b c e h1 h2
  nlinarith [h385,h165,hs]

/-- A nonzero base is therefore incompatible with these four square
classes. No positivity of the step is assumed. -/
theorem no_four_odd_reciprocal_square_pattern (n d a b c e : ℚ)
    (hn : n ≠ 0)
    (h385 : n + 385*d = 385*a^2)
    (h165 : n + 165*d = 165*b^2)
    (h105 : n + 105*d = 105*c^2)
    (h77 : n + 77*d = 77*e^2) : False :=
  hn (four_odd_reciprocal_base_zero n d a b c e h385 h165 h105 h77)


/-- The four-test core works for every even exponent, not just two. -/
theorem four_odd_reciprocal_even_base_zero (l : ℕ) (hl : 2 ∣ l)
    (n d a b c e : ℚ)
    (h385 : n+385*d=385*a^l) (h165 : n+165*d=165*b^l)
    (h105 : n+105*d=105*c^l) (h77 : n+77*d=77*e^l) : n=0 := by
  obtain ⟨t,ht⟩ := hl
  subst l
  apply four_odd_reciprocal_base_zero n d (a^t) (b^t) (c^t) (e^t)
  · simpa only [← pow_mul, Nat.mul_comm] using h385
  · simpa only [← pow_mul, Nat.mul_comm] using h165
  · simpa only [← pow_mul, Nat.mul_comm] using h105
  · simpa only [← pow_mul, Nat.mul_comm] using h77

/-- The three-test core works for every exponent divisible by three. -/
theorem no_three_odd_reciprocal_multiple_three (l : ℕ) (hl : 3 ∣ l)
    (n d a b c : ℚ) (hn : 0<n) (hpos : 0<n+9*d)
    (h45 : n+45*d=45*a^l) (h9 : n+9*d=9*b^l)
    (h5 : n+5*d=5*c^l) : False := by
  have hb : 0 < b^l := by nlinarith [h9]
  have hab : a^l < b^l := by nlinarith [h45,h9]
  have hAP : a^l+c^l=2*b^l := by nlinarith [h45,h9,h5]
  rcases Erdos672CubicApplications.powers_multiple_three_AP l hl a b c hAP with h | h
  · linarith [h.1]
  · linarith [h.1]

/-- The three-reciprocal test is unconditional for cubic powers, using the
independently checked rational three-cubes descent. -/
theorem no_three_odd_reciprocal_cube_pattern (n d a b c : ℚ)
    (hn : 0 < n) (hpos : 0 < n+9*d)
    (h45 : n+45*d=45*a^3)
    (h9 : n+9*d=9*b^3)
    (h5 : n+5*d=5*c^3) : False := by
  have hb : 0 < b^3 := by nlinarith [h9]
  have hab : a^3 < b^3 := by nlinarith [h45,h9]
  have hAP : a^3+c^3=2*b^3 := by nlinarith [h45,h9,h5]
  exact Erdos672CubicApplications.no_nonconstant_positive_cubes a b c hb (ne_of_lt hab) hAP

/-- Arithmetic data for the explicit even and odd reciprocal tests. -/
theorem reciprocal_pattern_arithmetic :
    (385:ℚ) * 3 = 1155 ∧ 165*7 = 1155 ∧
    105*11 = 1155 ∧ 77*15 = 1155 ∧
    (45:ℚ) * 1 = 45 ∧ 9*5=45 ∧ 5*9=45 ∧
    385 % 4 = 1 ∧ 165 % 4 = 1 ∧ 105 % 4 = 1 ∧ 77 % 4 = 1 ∧
    45 % 4 = 1 ∧ 9 % 4 = 1 ∧ 5 % 4 = 1 := by
  norm_num

/-- Numerical margins for the explicit (very large) length cutoffs. -/
theorem explicit_cutoff_margins :
    (24255:ℚ)/160000 < (1:ℚ)/4-1/11 ∧
    (8505:ℚ)/64000 < (1:ℚ)/3-1/5 := by
  norm_num

/-- Rational upper bound on the first few logarithmic correction terms.
    The comparison with the infinite logarithmic series is a paper step. -/
def primeCorrectionUpper (p : ℚ) : ℚ :=
  1/(2*p^2)+1/(3*p^3)+1/(4*p^4)+1/(5*p^5)+1/(6*p^5*(p-1))

/-- Rational exponential-series expression used for the two examples. -/
def expUpper5 (x : ℚ) : ℚ :=
  1+x+x^2/2+x^3/6+x^4/24+x^5/120+(x^6/720)/(1-x/7)

/-- Exact odd-prime list for the finite correction certificate. -/
theorem odd_primes_through_seventy :
    ((Finset.range 71).filter Nat.Prime).erase 2 =
      ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67} : Finset ℕ) := by
  decide

/-- Rational margin for the `D_2 < 1/8` paper bound. The odd-integer tail
    and the infinite logarithmic series are not formalized here. -/
theorem prime_correction_rational_margin :
    primeCorrectionUpper 3+primeCorrectionUpper 5+primeCorrectionUpper 7+
    primeCorrectionUpper 11+primeCorrectionUpper 13+primeCorrectionUpper 17+
    primeCorrectionUpper 19+primeCorrectionUpper 23+primeCorrectionUpper 29+
    primeCorrectionUpper 31+primeCorrectionUpper 37+primeCorrectionUpper 41+
    primeCorrectionUpper 43+primeCorrectionUpper 47+primeCorrectionUpper 53+
    primeCorrectionUpper 59+primeCorrectionUpper 61+primeCorrectionUpper 67+
    (1:ℚ)/272 < 1/8 := by
  norm_num [primeCorrectionUpper]

/-- Rational components of the bounded-exception/large-prime-tail examples.
    The Bonferroni sieve and logarithmic/exponential comparisons are not formalized. -/
theorem tail_dichotomy_rational_checks :
    expUpper5 (9/8) < 31/10 ∧ expUpper5 (17/8) < 17/2 ∧
    (10:ℚ)/31-1/24-1/2000 > 7/25 ∧
    (2:ℚ)/17-2/315-1/2000 > 11/100 ∧
    (2:ℚ)^8/(Nat.factorial 8 : ℚ) = 2/315 ∧
    (3:ℚ)/10 < 1/3 ∧ (1:ℚ)/8 < 1/7 := by
  norm_num [expUpper5]

#print axioms centered_row_nonzero
#print axioms activity_iff_step_unit
#print axioms distance_rows_differ_of_prime_not_dividing_gap
#print axioms four_odd_reciprocal_base_zero
#print axioms no_four_odd_reciprocal_square_pattern
#print axioms four_odd_reciprocal_even_base_zero
#print axioms no_three_odd_reciprocal_multiple_three
#print axioms no_three_odd_reciprocal_cube_pattern
#print axioms reciprocal_pattern_arithmetic
#print axioms explicit_cutoff_margins
#print axioms odd_primes_through_seventy
#print axioms prime_correction_rational_margin
#print axioms tail_dichotomy_rational_checks

end Erdos672HarmonicCenterCore
