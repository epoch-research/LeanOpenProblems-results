import Submission.CancellationCore

/-!
# Supported logarithms and cancellation weights

The signed valuation difference is expressed using `Nat.factorization`, so this
file is independent of any local valuation or Gram-matrix construction.  All
sums are over a `Finset ℕ`.  Full prime support of `a + b` gives the strict
signed-sum inequality, the exact negative-part identity, and the individual
weighted absolute-value bound used in the row budget.

No primality assumption on the members of the indexing finset is necessary:
factorization vanishes at nonprimes, and the logarithm of a natural number is
nonnegative (including its default value at zero).
-/

open scoped BigOperators

namespace E126Support

/-- The unguarded real signed valuation difference; its arithmetic identities
below are used only when `a ≠ b`. -/
noncomputable def realDelta (p a b : ℕ) : ℝ :=
  (((a : ℤ) - b).natAbs.factorization p : ℝ) - ((a + b).factorization p : ℝ)

/-- The logarithmic cancellation height from the gcd-only core. -/
noncomputable def C (a b : ℕ) : ℝ :=
  Real.log (E126Independent.cancelExp a b : ℝ)

lemma natAbs_sub_pos {a b : ℕ} (hab : a ≠ b) :
    0 < ((a : ℤ) - b).natAbs := by
  apply Int.natAbs_pos.mpr
  exact sub_ne_zero.mpr (by exact_mod_cast hab)

lemma natAbs_sub_lt_add {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((a : ℤ) - b).natAbs < a + b := by
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have h : |(a : ℤ) - b| < (a : ℤ) + b := abs_lt.mpr ⟨by omega, by omega⟩
  have h' : (((a : ℤ) - b).natAbs : ℤ) < ((a + b : ℕ) : ℤ) := by
    simpa only [Int.natCast_natAbs, Nat.cast_add] using h
  exact_mod_cast h'

lemma realDelta_symm (p a b : ℕ) : realDelta p a b = realDelta p b a := by
  have h : ((a : ℤ) - b).natAbs = ((b : ℤ) - a).natAbs := by
    rw [← Int.natAbs_neg ((b : ℤ) - a), neg_sub]
  simp only [realDelta, h, Nat.add_comm a b]

/-- The exact logarithm expansion over any finset containing the prime support.
It also holds for `n = 0`, using Mathlib's default values. -/
lemma log_eq_sum_factorization {S : Finset ℕ} {n : ℕ}
    (hsupport : n.primeFactors ⊆ S) :
    Real.log (n : ℝ) = ∑ p ∈ S, Real.log (p : ℝ) * (n.factorization p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  rw [Finsupp.sum_of_support_subset n.factorization hsupport
    (fun p t => (t : ℝ) * Real.log (p : ℝ)) (by intros; simp)]
  apply Finset.sum_congr rfl
  intro p _
  exact mul_comm _ _

/-- Omitting prime-factor contributions can only decrease a natural logarithm. -/
lemma sum_log_factorization_le (S : Finset ℕ) (n : ℕ) :
    (∑ p ∈ S, Real.log (p : ℝ) * (n.factorization p : ℝ)) ≤ Real.log (n : ℝ) := by
  calc
    (∑ p ∈ S, Real.log (p : ℝ) * (n.factorization p : ℝ)) ≤
        ∑ p ∈ S ∪ n.primeFactors, Real.log (p : ℝ) * (n.factorization p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro p _ _
      exact mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
    _ = Real.log (n : ℝ) :=
      (log_eq_sum_factorization Finset.subset_union_right).symm

/-- Full support is needed for the sum, but not for the difference. -/
lemma sum_weight_le_log_sub {S : Finset ℕ} {a b : ℕ}
    (hsupport : (a + b).primeFactors ⊆ S) :
    (∑ p ∈ S, Real.log (p : ℝ) * realDelta p a b) ≤
      Real.log (((a : ℤ) - b).natAbs : ℝ) - Real.log ((a + b : ℕ) : ℝ) := by
  rw [log_eq_sum_factorization hsupport]
  simp only [realDelta, mul_sub, Finset.sum_sub_distrib]
  exact sub_le_sub_right (sum_log_factorization_le S ((a : ℤ) - b).natAbs) _

/-- The strictly negative signed sum, using `0 < |a-b| < a+b`. -/
lemma sum_weight_neg {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hsupport : (a + b).primeFactors ⊆ S) :
    (∑ p ∈ S, Real.log (p : ℝ) * realDelta p a b) < 0 := by
  have hd : (0 : ℝ) < ((a : ℤ) - b).natAbs := by
    exact_mod_cast natAbs_sub_pos hab
  have hlt : (((a : ℤ) - b).natAbs : ℝ) < ((a + b : ℕ) : ℝ) := by
    exact_mod_cast natAbs_sub_lt_add ha hb
  exact (sum_weight_le_log_sub hsupport).trans_lt
    (sub_neg.mpr (Real.log_lt_log hd hlt))

/-- The cancellation quotient has no new prime factors. -/
lemma cancelExp_primeFactors_subset {S : Finset ℕ} {a b : ℕ}
    (hsupport : (a + b).primeFactors ⊆ S) :
    (E126Independent.cancelExp a b).primeFactors ⊆ S := by
  by_cases hsum : a + b = 0
  · simp [E126Independent.cancelExp, hsum]
  · exact (Nat.primeFactors_mono
      (Nat.div_dvd_of_dvd (E126Independent.cancelDen_dvd_sum a b)) hsum).trans hsupport

/-- The exponent in the quotient is exactly the negative part of the signed
valuation difference.  The subtraction on the right is natural subtraction. -/
lemma factorization_cancelExp {a b : ℕ} (hab : a ≠ b) (p : ℕ) :
    (E126Independent.cancelExp a b).factorization p =
      (a + b).factorization p - ((a : ℤ) - b).natAbs.factorization p := by
  have hsum : a + b ≠ 0 := by omega
  have hdiff : ((a : ℤ) - b).natAbs ≠ 0 := (natAbs_sub_pos hab).ne'
  rw [E126Independent.cancelExp,
    Nat.factorization_div (E126Independent.cancelDen_dvd_sum a b),
    E126Independent.cancelDen_eq_gcd_abs_sub, Nat.factorization_gcd hsum hdiff]
  simp only [Finsupp.tsub_apply, Finsupp.inf_apply]
  omega

/-- Real negative parts of a difference of naturals agree with natural subtraction. -/
lemma natCast_sub_negPart (m n : ℕ) :
    (|(m : ℝ) - (n : ℝ)| - ((m : ℝ) - (n : ℝ))) / 2 = ((n - m : ℕ) : ℝ) := by
  by_cases h : m ≤ n
  · have h' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (sub_nonpos.mpr h'), Nat.cast_sub h]
    ring
  · have h' : n ≤ m := by omega
    have hreal : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast h'
    rw [abs_of_nonneg (sub_nonneg.mpr hreal), Nat.sub_eq_zero_of_le h']
    simp

lemma negPart_weight_eq_log_mul_factorization {a b : ℕ} (hab : a ≠ b) (p : ℕ) :
    (|Real.log (p : ℝ) * realDelta p a b| - Real.log (p : ℝ) * realDelta p a b) / 2 =
      Real.log (p : ℝ) * ((E126Independent.cancelExp a b).factorization p : ℝ) := by
  rw [factorization_cancelExp hab, abs_mul,
    abs_of_nonneg (Real.log_natCast_nonneg p)]
  calc
    (Real.log (p : ℝ) * |realDelta p a b| -
        Real.log (p : ℝ) * realDelta p a b) / 2 =
        Real.log (p : ℝ) * ((|realDelta p a b| - realDelta p a b) / 2) := by ring
    _ = _ := by rw [realDelta, natCast_sub_negPart]

/-- The exact supported cancellation identity. -/
lemma sum_negPart_eq_C {S : Finset ℕ} {a b : ℕ} (hab : a ≠ b)
    (hsupport : (a + b).primeFactors ⊆ S) :
    (∑ p ∈ S,
      (|Real.log (p : ℝ) * realDelta p a b| - Real.log (p : ℝ) * realDelta p a b) / 2) =
      C a b := by
  simp_rw [negPart_weight_eq_log_mul_factorization hab]
  exact (log_eq_sum_factorization (cancelExp_primeFactors_subset hsupport)).symm

/-- A sum-separated form of the cancellation identity. -/
lemma sum_abs_sub_sum_div_two_eq_C {S : Finset ℕ} {a b : ℕ} (hab : a ≠ b)
    (hsupport : (a + b).primeFactors ⊆ S) :
    ((∑ p ∈ S, |Real.log (p : ℝ) * realDelta p a b|) -
      (∑ p ∈ S, Real.log (p : ℝ) * realDelta p a b)) / 2 = C a b := by
  simpa only [← Finset.sum_div, Finset.sum_sub_distrib] using
    sum_negPart_eq_C hab hsupport

/-- The total positive part is strictly smaller than the cancellation height. -/
lemma sum_posPart_lt_C {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hsupport : (a + b).primeFactors ⊆ S) :
    (∑ p ∈ S,
      (|Real.log (p : ℝ) * realDelta p a b| + Real.log (p : ℝ) * realDelta p a b) / 2) <
      C a b := by
  have hneg := sum_weight_neg ha hb hab hsupport
  have hC := sum_abs_sub_sum_div_two_eq_C hab hsupport
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith

/-- A finite signed-sum bound: if the total is nonpositive, every absolute value
is at most the sum of the negative parts. -/
lemma abs_le_sum_negPart_of_sum_nonpos {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hsum : (∑ i ∈ s, w i) ≤ 0) {i : ι} (hi : i ∈ s) :
    |w i| ≤ ∑ j ∈ s, (|w j| - w j) / 2 := by
  have hn (j : ι) : 0 ≤ (|w j| - w j) / 2 := by
    linarith [le_abs_self (w j)]
  have hp (j : ι) : 0 ≤ (|w j| + w j) / 2 := by
    linarith [neg_abs_le (w j)]
  have hnegative := Finset.single_le_sum (fun j (_ : j ∈ s) => hn j) hi
  have hpositive := Finset.single_le_sum (fun j (_ : j ∈ s) => hp j) hi
  have hbudget : (∑ j ∈ s, (|w j| + w j) / 2) ≤
      ∑ j ∈ s, (|w j| - w j) / 2 := by
    rw [← Finset.sum_div, ← Finset.sum_div,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  by_cases h : 0 ≤ w i
  · rw [abs_of_nonneg h] at hpositive ⊢
    linarith
  · have h' : w i ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos h'] at hnegative ⊢
    linarith

lemma abs_weight_le_C {S : Finset ℕ} {a b p : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hsupport : (a + b).primeFactors ⊆ S) (hp : p ∈ S) :
    |Real.log (p : ℝ) * realDelta p a b| ≤ C a b := by
  rw [← sum_negPart_eq_C hab hsupport]
  exact abs_le_sum_negPart_of_sum_nonpos S (fun q => Real.log (q : ℝ) * realDelta q a b)
    (sum_weight_neg ha hb hab hsupport).le hp

/-- The pointwise estimate used when taking the row maximum at each prime. -/
lemma log_mul_abs_realDelta_le_C {S : Finset ℕ} {a b p : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hsupport : (a + b).primeFactors ⊆ S) (hp : p ∈ S) :
    Real.log (p : ℝ) * |realDelta p a b| ≤ C a b := by
  simpa only [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg p)] using
    abs_weight_le_C ha hb hab hsupport hp

lemma C_symm (a b : ℕ) : C a b = C b a := by
  simp only [C, E126Independent.cancelExp,
    E126Independent.cancelDen_symm a b, Nat.add_comm a b]

lemma C_nonneg (a b : ℕ) : 0 ≤ C a b :=
  Real.log_natCast_nonneg _

lemma C_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    0 < C a b := by
  apply Real.log_pos
  have h := E126Independent.two_le_cancelExp ha hb hab
  have h' : (2 : ℝ) ≤ (E126Independent.cancelExp a b : ℝ) := by exact_mod_cast h
  linarith

/-- The direct logarithmic triangle bound from the cancellation core. -/
lemma C_triangle {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hak : a ≠ k) (hkb : k ≠ b) :
    C a b ≤ 2 * (C a k + C k b) :=
  E126Independent.log_cancelExp_triangle ha hb hk hak hkb

/-- The same bound with the intermediate label in the second slot of both terms. -/
lemma C_triangle_right {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hak : a ≠ k) (hbk : b ≠ k) :
    C a b ≤ 2 * (C a k + C b k) := by
  simpa only [C_symm k b] using C_triangle ha hb hk hak hbk.symm

end E126Support
