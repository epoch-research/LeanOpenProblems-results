import Submission.Erdos68Carry

/-!
# A gcd obstruction to rationality of the factorial-minus-one series

This is a conditional reduction, not a proof that the series is irrational.
The integer `Erdos68Carry.C n` is the ceiling of the exact factorial-scaled
finite partial sum.  If the series has rational value `q`, then for
`n ≥ max 3 (max q.den q.num.natAbs)` the ceiling is exactly `n! * q`.
Moreover it divides `(n!)²`, so all of its prime divisors are at most `n`.

The only imports are the existing carry/window development and Mathlib; the
conjecture in `Spec.lean` is not imported or assumed.
-/

namespace Erdos68RationalObstruction

open Erdos68Window Erdos68Carry

/-- The infinite series is strictly positive, not merely nonnegative. -/
theorem series_pos : 0 < series := by
  exact series_summable.tsum_pos (fun n => (term_pos n).le) 0 (term_pos 0)

/-- The finite partial sum is positive as soon as it includes its first term. -/
theorem partial_sum_pos (n : ℕ) (hn : 2 ≤ n) : 0 < A n := by
  unfold A
  apply Finset.sum_pos
  · intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hF : 2 ≤ k.factorial := by simpa using (Nat.factorial_le hk2)
    have hFq : (2 : ℚ) ≤ (k.factorial : ℚ) := by exact_mod_cast hF
    have hd : (0 : ℚ) < (k.factorial : ℚ) - 1 := by linarith
    positivity
  · exact ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩

/-- The finite ceiling itself is strictly positive for every `n ≥ 2`,
independently of any rationality hypothesis. -/
theorem C_pos (n : ℕ) (hn : 2 ≤ n) : 0 < C n := by
  have hfac : (0 : ℚ) < (n.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos n
  change 0 < ⌈scaledPartial n⌉
  apply Int.ceil_pos.mpr
  exact mul_pos hfac (partial_sum_pos n hn)

/-- Every rational candidate for the series has strictly positive numerator. -/
theorem rational_numerator_pos (q : ℚ) (hq : series = (q : ℝ)) : 0 < q.num := by
  have hqposR : (0 : ℝ) < (q : ℝ) := by rw [← hq]; exact series_pos
  have hqpos : (0 : ℚ) < q := Rat.cast_pos.mp hqposR
  exact Rat.num_pos.mpr hqpos

/-- A nonzero rational numerator has its divisors bounded by its absolute value. -/
theorem numerator_divisor_le (q : ℚ) (hq : series = (q : ℝ))
    {d : ℕ} (hd : d ∣ q.num.natAbs) : d ≤ q.num.natAbs := by
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (ne_of_gt (rational_numerator_pos q hq))) hd

/-- The positive denominator has all its divisors bounded by its value. -/
theorem denominator_divisor_le (q : ℚ) {d : ℕ} (hd : d ∣ q.den) : d ≤ q.den :=
  Nat.le_of_dvd q.den_pos hd

/-- If the index dominates the fixed numerator and denominator, it also dominates
all their prime divisors.  The numerator's positivity is essential here. -/
theorem numerator_denominator_prime_bounds (q : ℚ) (hq : series = (q : ℝ))
    (n : ℕ) (hnum : q.num.natAbs ≤ n) (hden : q.den ≤ n) :
    (∀ p : ℕ, p.Prime → p ∣ q.num.natAbs → p ≤ n) ∧
      (∀ p : ℕ, p.Prime → p ∣ q.den → p ≤ n) := by
  constructor
  · intro p _ hp
    exact (numerator_divisor_le q hq hp).trans hnum
  · intro p _ hp
    exact (denominator_divisor_le q hp).trans hden

/-- Once `q.den ≤ n`, the denominator divides `n!`; no primality assumption
on the denominator is involved. -/
theorem denominator_dvd_factorial (q : ℚ) (n : ℕ) (hden : q.den ≤ n) :
    q.den ∣ n.factorial :=
  Nat.dvd_factorial q.den_pos hden

/-- The factorial multiple of an arbitrary rational has an explicit integer
value as soon as its positive denominator divides the factorial. -/
theorem factorial_mul_rat_eq_num_mul_div (q : ℚ) (n : ℕ) (hden : q.den ≤ n) :
    (n.factorial : ℝ) * (q : ℝ) =
      ((q.num * ((n.factorial / q.den : ℕ) : ℤ) : ℤ) : ℝ) := by
  have hdvd := denominator_dvd_factorial q n hden
  have hfac : (n.factorial : ℝ) =
      (q.den : ℝ) * ((n.factorial / q.den : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hqmul : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num q
  calc
    (n.factorial : ℝ) * (q : ℝ) =
        ((q : ℝ) * (q.den : ℝ)) * ((n.factorial / q.den : ℕ) : ℝ) := by
      rw [hfac]
      ring
    _ = (q.num : ℝ) * ((n.factorial / q.den : ℕ) : ℝ) := by rw [hqmul]
    _ = ((q.num * ((n.factorial / q.den : ℕ) : ℤ) : ℤ) : ℝ) := by push_cast; rfl

/-- From index `3` onward, a rational value whose denominator is at most `n`
forces the finite ceiling to equal the true factorial-scaled infinite sum. -/
theorem rational_C_eq_scaled_series (q : ℚ) (hq : series = (q : ℝ))
    (n : ℕ) (hn : 3 ≤ n) (hden : q.den ≤ n) :
    (C n : ℝ) = (n.factorial : ℝ) * series := by
  have hz := factorial_mul_rat_eq_num_mul_div q n hden
  rw [← hq] at hz
  exact C_eq_scaled_series_of_integer n hn _ hz

/-- The same identity as an exact equation of integers, with the factorial
quotient made explicit. -/
theorem rational_C_eq_num_mul_div (q : ℚ) (hq : series = (q : ℝ))
    (n : ℕ) (hn : 3 ≤ n) (hden : q.den ≤ n) :
    C n = q.num * ((n.factorial / q.den : ℕ) : ℤ) := by
  have hc := rational_C_eq_scaled_series q hq n hn hden
  have hz := factorial_mul_rat_eq_num_mul_div q n hden
  rw [← hq] at hz
  have hc' : (C n : ℝ) =
      ((q.num * ((n.factorial / q.den : ℕ) : ℤ) : ℤ) : ℝ) := hc.trans hz
  exact_mod_cast hc'

/-- Under rationality, the ceiling divides `(n!)²` as soon as `n` bounds both
the numerator and denominator.  The two factors are the numerator and the
factorial quotient, each of which divides `n!`. -/
theorem rational_C_natAbs_dvd_factorial_sq (q : ℚ) (hq : series = (q : ℝ))
    (n : ℕ) (hn : 3 ≤ n) (hnum : q.num.natAbs ≤ n) (hden : q.den ≤ n) :
    (C n).natAbs ∣ n.factorial ^ 2 := by
  have hnumpos : 0 < q.num.natAbs :=
    Int.natAbs_pos.mpr (ne_of_gt (rational_numerator_pos q hq))
  have hnumdvd : q.num.natAbs ∣ n.factorial := Nat.dvd_factorial hnumpos hnum
  have hquotdvd : n.factorial / q.den ∣ n.factorial :=
    Nat.div_dvd_of_dvd (denominator_dvd_factorial q n hden)
  rw [rational_C_eq_num_mul_div q hq n hn hden, Int.natAbs_mul, Int.natAbs_natCast]
  simpa only [pow_two] using Nat.mul_dvd_mul hnumdvd hquotdvd

/-- Every prime factor of the integer ceiling is at most the index. -/
theorem rational_C_prime_factor_le (q : ℚ) (hq : series = (q : ℝ))
    (n : ℕ) (hn : 3 ≤ n) (hnum : q.num.natAbs ≤ n) (hden : q.den ≤ n)
    (p : ℕ) (hp : p.Prime) (hpC : p ∣ (C n).natAbs) : p ≤ n := by
  have hp2 : p ∣ n.factorial ^ 2 :=
    dvd_trans hpC (rational_C_natAbs_dvd_factorial_sq q hq n hn hnum hden)
  exact hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hp2)

/-- The finite gcd test, stated entirely in natural-number arithmetic.  The
absolute value is used because the ceiling is represented as an integer. -/
def obstructionGcd (n : ℕ) : ℕ := Nat.gcd (C n).natAbs (n.factorial - 1)

/-- This is exactly the usual integer gcd of `C n` and `n! - 1`.
The factorial is positive even at indices zero and one, so the equality is
valid for every index. -/
theorem obstructionGcd_eq_int_gcd (n : ℕ) :
    obstructionGcd n = Int.gcd (C n) ((n.factorial : ℤ) - 1) := by
  have hfac : 1 ≤ n.factorial := Nat.factorial_pos n
  have hsub : ((n.factorial - 1 : ℕ) : ℤ) = (n.factorial : ℤ) - 1 := by
    rw [Nat.cast_sub hfac]
    norm_num
  rw [Int.gcd_eq_natAbs, ← hsub, Int.natAbs_natCast]
  rfl

/-- A ceiling prime divisor can equivalently be specified as an integer
rather than a divisor of the natural absolute value. -/
theorem rational_C_int_prime_factor_le (q : ℚ) (hq : series = (q : ℝ))
    (n : ℕ) (hn : 3 ≤ n) (hnum : q.num.natAbs ≤ n) (hden : q.den ≤ n)
    (p : ℕ) (hp : p.Prime) (hpC : (p : ℤ) ∣ C n) : p ≤ n :=
  rational_C_prime_factor_le q hq n hn hnum hden p hp (Int.natCast_dvd.mp hpC)

/-- A factorial and its predecessor are coprime at every index. -/
theorem factorial_coprime_sub_one (n : ℕ) :
    Nat.Coprime n.factorial (n.factorial - 1) := by
  exact (Nat.coprime_self_sub_right (Nat.factorial_pos n)).mpr
    (Nat.coprime_one_right n.factorial)

/-- Rationality makes the ceiling coprime to `n! - 1` once the index bounds
both the numerator and denominator and the tail estimate applies. -/
theorem rational_C_coprime_factorial_sub_one (q : ℚ) (hq : series = (q : ℝ))
    (n : ℕ) (hn : 3 ≤ n) (hnum : q.num.natAbs ≤ n) (hden : q.den ≤ n) :
    Nat.Coprime (C n).natAbs (n.factorial - 1) := by
  have hpow := (factorial_coprime_sub_one n).pow_left 2
  exact hpow.coprime_dvd_left (rational_C_natAbs_dvd_factorial_sq q hq n hn hnum hden)

/-- Pointwise gcd consequence, with all index requirements explicit. -/
theorem rational_gcd_eq_one (q : ℚ) (hq : series = (q : ℝ))
    (n : ℕ) (hn : 3 ≤ n) (hnum : q.num.natAbs ≤ n) (hden : q.den ≤ n) :
    obstructionGcd n = 1 := by
  exact Nat.coprime_iff_gcd_eq_one.mp
    (rational_C_coprime_factorial_sub_one q hq n hn hnum hden)

/-- An explicit threshold gives the ceiling identity, positivity, the bound
on its prime factors, and the gcd conclusion simultaneously. -/
theorem rational_eventually_C_smooth_and_coprime (q : ℚ) (hq : series = (q : ℝ)) :
    ∀ n ≥ max 3 (max q.den q.num.natAbs),
      (C n : ℝ) = (n.factorial : ℝ) * series ∧
      0 < C n ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ C n → p ≤ n) ∧
      obstructionGcd n = 1 := by
  intro n hn
  obtain ⟨hn3, hrest⟩ := max_le_iff.mp hn
  obtain ⟨hden, hnum⟩ := max_le_iff.mp hrest
  exact ⟨rational_C_eq_scaled_series q hq n hn3 hden,
    C_pos n (by omega),
    rational_C_int_prime_factor_le q hq n hn3 hnum hden,
    rational_gcd_eq_one q hq n hn3 hnum hden⟩

/-- The full eventual conclusion with the original integer gcd and an
existential rationality premise. -/
theorem rational_implies_eventual_structure
    (h : ∃ q : ℚ, series = (q : ℝ)) :
    ∃ M : ℕ, ∀ n ≥ M,
      (C n : ℝ) = (n.factorial : ℝ) * series ∧
      0 < C n ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ C n → p ≤ n) ∧
      Int.gcd (C n) ((n.factorial : ℤ) - 1) = 1 := by
  obtain ⟨q, hq⟩ := h
  refine ⟨max 3 (max q.den q.num.natAbs), ?_⟩
  intro n hn
  obtain ⟨hc, hpos, hprime, hg⟩ := rational_eventually_C_smooth_and_coprime q hq n hn
  refine ⟨hc, hpos, hprime, ?_⟩
  rwa [← obstructionGcd_eq_int_gcd]

/-- Existential formulation: a rational series forces the gcd to be one at
all sufficiently large indices. -/
theorem rational_implies_eventually_gcd_eq_one
    (h : ∃ q : ℚ, series = (q : ℝ)) :
    ∃ M : ℕ, ∀ n ≥ M, obstructionGcd n = 1 := by
  obtain ⟨q, hq⟩ := h
  refine ⟨max 3 (max q.den q.num.natAbs), ?_⟩
  intro n hn
  exact (rational_eventually_C_smooth_and_coprime q hq n hn).2.2.2

/-- The same eventual gcd-one conclusion written with `Int.gcd`. -/
theorem rational_implies_eventually_int_gcd_eq_one
    (h : ∃ q : ℚ, series = (q : ℝ)) :
    ∃ M : ℕ, ∀ n ≥ M, Int.gcd (C n) ((n.factorial : ℤ) - 1) = 1 := by
  obtain ⟨M, hM⟩ := rational_implies_eventual_structure h
  exact ⟨M, fun n hn => (hM n hn).2.2.2⟩

/-- A single nontrivial gcd excludes every rational candidate whose numerator
and denominator are both bounded by the index. -/
theorem gcd_obstruction_excludes_bounded_rat (n : ℕ) (hn : 3 ≤ n)
    (hg : 1 < obstructionGcd n) (q : ℚ) (hq : series = (q : ℝ)) :
    n < q.den ∨ n < q.num.natAbs := by
  by_contra h
  push Not at h
  have h1 := rational_gcd_eq_one q hq n hn h.2 h.1
  rw [h1] at hg
  omega

/-- Every nontrivial gcd provides a prime larger than the index that divides
both the ceiling and the factorial minus one. -/
theorem gcd_obstruction_yields_large_prime (n : ℕ) (hg : 1 < obstructionGcd n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℤ) ∣ C n ∧ p ∣ n.factorial - 1 := by
  have hg1 : obstructionGcd n ≠ 1 := by omega
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
  have hpC : p ∣ (C n).natAbs :=
    dvd_trans hpg (Nat.gcd_dvd_left (C n).natAbs (n.factorial - 1))
  have hpm : p ∣ n.factorial - 1 :=
    dvd_trans hpg (Nat.gcd_dvd_right (C n).natAbs (n.factorial - 1))
  have hpn : n < p := by
    by_contra hnp
    have hpf : p ∣ n.factorial := Nat.dvd_factorial hp.pos (Nat.le_of_not_gt hnp)
    have hpone : p ∣ 1 := by
      have hdiff := Nat.dvd_sub hpf hpm
      rwa [Nat.sub_sub_self (Nat.factorial_pos n)] at hdiff
    exact hp.not_dvd_one hpone
  exact ⟨p, hp, hpn, Int.natCast_dvd.mpr hpC, hpm⟩

/-- Conversely, a common prime (in fact any common prime) produces a gcd
larger than one at every index where the ceiling is positive. -/
theorem gcd_obstruction_iff_large_prime (n : ℕ) (hn : 2 ≤ n) :
    1 < obstructionGcd n ↔
      ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℤ) ∣ C n ∧ p ∣ n.factorial - 1 := by
  constructor
  · exact gcd_obstruction_yields_large_prime n
  · rintro ⟨p, hp, _, hpC, hpm⟩
    have hgpos : 0 < obstructionGcd n := by
      exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (ne_of_gt (C_pos n hn)))
    have hpg : p ∣ obstructionGcd n := Nat.dvd_gcd (Int.natCast_dvd.mp hpC) hpm
    have hpg_le : p ≤ obstructionGcd n := Nat.le_of_dvd hgpos hpg
    exact lt_of_lt_of_le hp.one_lt hpg_le

/-- Infinitely far out, even an arbitrary prime divisor of a ceiling larger
than its index would already rule out rationality. -/
theorem irrational_of_unbounded_large_C_prime_factors
    (h : ∀ M : ℕ, ∃ n ≥ M, ∃ p : ℕ,
      p.Prime ∧ n < p ∧ (p : ℤ) ∣ C n) : Irrational series := by
  by_contra hi
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hi
  obtain ⟨n, hn, p, hp, hnp, hpC⟩ := h (max 3 (max q.den q.num.natAbs))
  have hp_le := (rational_eventually_C_smooth_and_coprime q hq n hn).2.2.1 p hp hpC
  exact (not_lt_of_ge hp_le) hnp

/-- The unbounded-witness form of the conditional irrationality reduction. -/
theorem irrational_of_unbounded_gcd_obstructions
    (h : ∀ M : ℕ, ∃ n ≥ M, 1 < obstructionGcd n) : Irrational series := by
  by_contra hi
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hi
  obtain ⟨M, hM⟩ := rational_implies_eventually_gcd_eq_one ⟨q, hq⟩
  obtain ⟨n, hn, hg⟩ := h M
  rw [hM n hn] at hg
  omega

/-- If the gcd is nontrivial at infinitely many indices, the series is
irrational.  This does not assert that the set is actually infinite. -/
theorem irrational_of_infinite_gcd_obstructions
    (h : {n : ℕ | 1 < obstructionGcd n}.Infinite) : Irrational series := by
  apply irrational_of_unbounded_gcd_obstructions
  intro M
  obtain ⟨n, hn, hgt⟩ := h.exists_gt M
  exact ⟨n, le_of_lt hgt, hn⟩

/-- The same reduction with the usual integer gcd and the series written out,
matching the formulation of the original problem. -/
theorem irrational_of_infinite_integer_gcd_obstructions
    (h : {n : ℕ | 1 < Int.gcd (C n) ((n.factorial : ℤ) - 1)}.Infinite) :
    Irrational (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) := by
  change Irrational series
  apply irrational_of_unbounded_gcd_obstructions
  intro M
  obtain ⟨n, hn, hgt⟩ := h.exists_gt M
  refine ⟨n, le_of_lt hgt, ?_⟩
  rwa [obstructionGcd_eq_int_gcd]

/-- A finite check: the obstruction does occur at index 21.  This does not
establish the infinitely many occurrences needed by the reduction above. -/
theorem C_twenty_one : C 21 = 64042432439776061605 := by
  norm_num [C, scaledPartial, A, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.factorial]

theorem obstructionGcd_twenty_one : obstructionGcd 21 = 23 := by
  norm_num [obstructionGcd, C_twenty_one, Nat.factorial]

/-- The explicit obstruction at index 21 excludes simultaneously small
numerators and denominators for any rational value of the series. -/
theorem rational_num_or_den_gt_twenty_one (q : ℚ) (hq : series = (q : ℝ)) :
    21 < q.den ∨ 21 < q.num.natAbs := by
  apply gcd_obstruction_excludes_bounded_rat 21 (by norm_num) _ q hq
  rw [obstructionGcd_twenty_one]
  norm_num

end Erdos68RationalObstruction

-- Reproducible axiom audit for the central statements and the finite example.
#print axioms Erdos68RationalObstruction.series_pos
#print axioms Erdos68RationalObstruction.C_pos
#print axioms Erdos68RationalObstruction.denominator_dvd_factorial
#print axioms Erdos68RationalObstruction.rational_C_eq_num_mul_div
#print axioms Erdos68RationalObstruction.rational_C_natAbs_dvd_factorial_sq
#print axioms Erdos68RationalObstruction.rational_C_int_prime_factor_le
#print axioms Erdos68RationalObstruction.rational_eventually_C_smooth_and_coprime
#print axioms Erdos68RationalObstruction.rational_implies_eventual_structure
#print axioms Erdos68RationalObstruction.rational_implies_eventually_gcd_eq_one
#print axioms Erdos68RationalObstruction.rational_implies_eventually_int_gcd_eq_one
#print axioms Erdos68RationalObstruction.gcd_obstruction_iff_large_prime
#print axioms Erdos68RationalObstruction.irrational_of_unbounded_large_C_prime_factors
#print axioms Erdos68RationalObstruction.irrational_of_unbounded_gcd_obstructions
#print axioms Erdos68RationalObstruction.irrational_of_infinite_gcd_obstructions
#print axioms Erdos68RationalObstruction.irrational_of_infinite_integer_gcd_obstructions
#print axioms Erdos68RationalObstruction.obstructionGcd_twenty_one
