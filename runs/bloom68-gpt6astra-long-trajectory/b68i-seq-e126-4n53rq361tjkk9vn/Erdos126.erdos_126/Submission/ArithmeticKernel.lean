import Submission.LocalArithmetic
import Submission.UltrametricBound
import Submission.GcdKernel

/-!
# Logarithmic arithmetic kernels

Weight the local prime depth by the logarithm of the prime, with orientation
`weightedDepth p a b = (primeDepth p a b : ℝ) * Real.log p`.
For positive distinct arguments whose sum is supported on a finite prime set,
the signed kernel is strictly positive and the positive kernel is exactly
`logK`.  These identities connect the local valuation kernels to the abstract
ultrametric cardinality bound.
-/

open scoped BigOperators

namespace Erdos126.Arithmetic

/-- The local depth times the logarithm of the prime, in that order. -/
noncomputable def weightedDepth (p a b : ℕ) : ℝ :=
  (primeDepth p a b : ℝ) * Real.log p

/-- Symmetry does not require positivity or distinctness. -/
theorem weightedDepth_symm (p a b : ℕ) : weightedDepth p a b = weightedDepth p b a := by
  simp only [weightedDepth, primeDepth_symm p a b]

/-- The logarithm of a natural number, including its junk value at zero, is nonnegative. -/
theorem weightedDepth_nonneg (p a b : ℕ) : 0 ≤ weightedDepth p a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

/-- Multiplication by the nonnegative prime logarithm preserves local ultrametricity. -/
theorem weightedDepth_ultrametric {p a b c : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    min (weightedDepth p a c) (weightedDepth p c b) ≤ weightedDepth p a b := by
  unfold weightedDepth
  rw [← min_mul_of_nonneg _ _ (Real.log_natCast_nonneg p), ← Nat.cast_min]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
  exact_mod_cast primeDepth_ultrametric hp ha hb hc hab hac hbc

/-- A finite set containing every prime factor recovers the natural logarithm.
No primality or positivity assumptions are needed for this identity. -/
lemma sum_factorization_log_eq (S : Finset ℕ) (n : ℕ) (hs : n.primeFactors ⊆ S) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization n]
  exact (Finsupp.sum_of_support_subset n.factorization hs
    (fun p k => (k : ℝ) * Real.log p) (by intro p hp; simp)).symm

/-- Any partial sum of the logarithmic prime factorization is at most the whole logarithm. -/
lemma sum_factorization_log_le (S : Finset ℕ) (n : ℕ) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) ≤ Real.log n := by
  calc
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) ≤
        ∑ p ∈ S ∪ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro p hp hnot
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    _ = Real.log n := sum_factorization_log_eq _ _ Finset.subset_union_right

/-- The logarithmically weighted signed valuation identity. -/
lemma weightedDepth_signed {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (if Elementary.primeBit p a ≠ Elementary.primeBit p b then weightedDepth p a b
      else -weightedDepth p a b) =
      (((a + b).factorization p : ℝ) - ((Nat.dist a b).factorization p : ℝ)) *
        Real.log p := by
  simpa only [weightedDepth, ite_mul, neg_mul] using
    congrArg (fun x : ℝ => x * Real.log p) (primeDepth_signed hp ha hb hab)

/-- The opposite-bit contribution is the weighted cancellation exponent. -/
lemma weightedDepth_positive {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (if Elementary.primeBit p a ≠ Elementary.primeBit p b then weightedDepth p a b
      else 0) = (primeCancel p a b : ℝ) * Real.log p := by
  simpa only [weightedDepth, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul] using
    congrArg (fun n : ℕ => (n : ℝ) * Real.log p) (primeDepth_positive hp ha hb hab)

/-- The signed kernel is the logarithm of the sum minus the supported part
of the logarithm of the absolute difference. -/
lemma weightedF_eq_log_sub (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hs : (a + b).primeFactors ⊆ S) :
    Erdos126.ultrametricF S weightedDepth Elementary.primeBit a b =
      Real.log ((a + b : ℕ) : ℝ) -
        ∑ p ∈ S, ((Nat.dist a b).factorization p : ℝ) * Real.log p := by
  unfold Erdos126.ultrametricF
  calc
    (∑ p ∈ S, if Elementary.primeBit p a ≠ Elementary.primeBit p b then
        weightedDepth p a b else -weightedDepth p a b) =
        ∑ p ∈ S, (((a + b).factorization p : ℝ) * Real.log p -
          ((Nat.dist a b).factorization p : ℝ) * Real.log p) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [weightedDepth_signed (hprime p hp) ha hb hab, sub_mul]
    _ = _ := by
      rw [Finset.sum_sub_distrib, sum_factorization_log_eq S (a + b) hs]

/-- The sum is strictly larger than the positive absolute difference, so the
compatible signed logarithmic kernel is strictly positive. -/
theorem weightedF_pos (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hs : (a + b).primeFactors ⊆ S) :
    0 < Erdos126.ultrametricF S weightedDepth Elementary.primeBit a b := by
  have hd : Nat.dist a b < a + b := by unfold Nat.dist; omega
  have hlog : Real.log (Nat.dist a b : ℝ) < Real.log ((a + b : ℕ) : ℝ) :=
    Real.log_lt_log (by exact_mod_cast Nat.dist_pos_of_ne hab) (by exact_mod_cast hd)
  rw [weightedF_eq_log_sub S hprime ha hb hab hs]
  exact sub_pos.mpr ((sum_factorization_log_le S (Nat.dist a b)).trans_lt hlog)

/-- Equal exponents at two force two into every prime support of the sum. -/
lemma two_mem_of_factorization_two_eq (S : Finset ℕ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hs : (a + b).primeFactors ⊆ S)
    (hv : a.factorization 2 = b.factorization 2) : 2 ∈ S := by
  apply hs
  apply Nat.prime_two.mem_primeFactors _ (by omega)
  apply (Nat.prime_two.dvd_iff_one_le_factorization (by omega : a + b ≠ 0)).mpr
  have hmin := factorization_add_dist_min Nat.prime_two ha hb hab
  simp [hv] at hmin
  have hle := min_le_left ((a + b).factorization 2) ((Nat.dist a b).factorization 2)
  omega

/-- Summing the local obligatory factor of two gives exactly the correction in `logK`. -/
lemma sum_two_correction (S : Finset ℕ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hs : (a + b).primeFactors ⊆ S) :
    (∑ p ∈ S, (if p = 2 ∧ a.factorization p = b.factorization p then (1 : ℝ) else 0) *
      Real.log p) = if a.factorization 2 = b.factorization 2 then Real.log 2 else 0 := by
  by_cases hv : a.factorization 2 = b.factorization 2
  · have htwo := two_mem_of_factorization_two_eq S ha hb hab hs hv
    simp [ite_and, ite_mul, hv, htwo]
  · simp [ite_and, ite_mul, hv]

/-- The positive weighted kernel is exactly the gcd-normalized logarithm,
with the compulsory factor of two removed. -/
theorem weightedK_eq_logK (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hs : (a + b).primeFactors ⊆ S) :
    Erdos126.ultrametricK S weightedDepth Elementary.primeBit a b = logK a b := by
  have hsg : (Nat.gcd a b).primeFactors ⊆ S :=
    (Nat.primeFactors_mono (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
      (by omega : a + b ≠ 0)).trans hs
  unfold Erdos126.ultrametricK
  calc
    (∑ p ∈ S, if Elementary.primeBit p a ≠ Elementary.primeBit p b then
        weightedDepth p a b else 0) =
        ∑ p ∈ S, (primeCancel p a b : ℝ) * Real.log p := by
      apply Finset.sum_congr rfl
      intro p hp
      exact weightedDepth_positive (hprime p hp) ha hb hab
    _ = (∑ p ∈ S, ((a + b).factorization p : ℝ) * Real.log p) -
        (∑ p ∈ S, ((Nat.gcd a b).factorization p : ℝ) * Real.log p) -
        (∑ p ∈ S, (if p = 2 ∧ a.factorization p = b.factorization p then (1 : ℝ) else 0) *
          Real.log p) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      rw [primeCancel_cast_eq (hprime p hp) ha hb hab,
        Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply]
      simp only [Nat.cast_min]
      ring
    _ = logK a b := by
      rw [sum_factorization_log_eq S (a + b) hs,
        sum_factorization_log_eq S (Nat.gcd a b) hsg, sum_two_correction S ha hb hab hs]
      rfl

end Erdos126.Arithmetic
