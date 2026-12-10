import Submission.PairDefs

/-! # Logarithmic weights of a pair

A partial sum of the prime contributions to `log n` is at most `log n`,
with equality if it includes all of `n.primeFactors`. Cancelling a gcd
subtracts the smaller of two exponents at each prime.
-/

namespace Erdos126

/-- The contribution of `p` to `log n`, zero outside `n.primeFactors`. -/
private noncomputable def logFactor (n p : ℕ) : ℝ :=
  (n.factorization p : ℝ) * Real.log p

private lemma logFactor_nonneg (n p : ℕ) : 0 ≤ logFactor n p :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

private lemma weight_eq_sub (p x y : ℕ) :
    weight p x y = logFactor (Nat.dist x y) p - logFactor (x + y) p := by
  simp only [weight, delta, logFactor, Int.cast_sub, Int.cast_natCast, sub_mul]

private lemma sum_logFactor {n : ℕ} {S : Finset ℕ} (hs : n.primeFactors ⊆ S) :
    ∑ p ∈ S, logFactor n p = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization]
  exact (n.factorization.sum_of_support_subset hs (fun p k => (k : ℝ) * Real.log p)
    (by simp)).symm

private lemma sum_logFactor_le (n : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, logFactor n p ≤ Real.log n := by
  calc
    _ ≤ ∑ p ∈ S ∪ n.primeFactors, logFactor n p :=
      Finset.sum_mono_set_of_nonneg (logFactor_nonneg n) Finset.subset_union_left
    _ = Real.log n := sum_logFactor Finset.subset_union_right

/-- After cancellation the exponent in the numerator is the positive part
of the original difference of exponents. Weighting by `log p ≥ 0` preserves this. -/
private lemma logFactor_div_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    max (logFactor a p - logFactor b p) 0 = logFactor (a / a.gcd b) p := by
  unfold logFactor
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Nat.factorization_gcd ha hb,
    Finsupp.tsub_apply, Finsupp.inf_apply, Nat.cast_sub inf_le_left, Nat.cast_min,
    sub_mul, min_mul_of_nonneg _ _ (Real.log_natCast_nonneg p), sub_inf, sub_self, sup_comm]

private lemma logFactor_sub_le_log {a b c p : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hc : a / a.gcd b ≤ c) : logFactor a p - logFactor b p ≤ Real.log c := by
  refine (le_max_left _ 0).trans ?_
  rw [logFactor_div_gcd ha.ne' hb.ne', logFactor, ← Real.log_pow, ← Nat.cast_pow]
  exact Real.log_le_log (by exact_mod_cast pow_pos hp.pos _)
    (by exact_mod_cast (Nat.ordProj_le p (Nat.div_gcd_pos_of_pos_left b ha).ne').trans hc)

private lemma dist_lt_sum {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : Nat.dist x y < x + y := by
  unfold Nat.dist
  omega

theorem sum_weight_nonpos {S : Finset ℕ} {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y)
    (hs : (x + y).primeFactors ⊆ S) : ∑ p ∈ S, weight p x y ≤ 0 := by
  simp_rw [weight_eq_sub]
  rw [Finset.sum_sub_distrib, sum_logFactor hs, sub_nonpos]
  apply (sum_logFactor_le _ _).trans
  exact (Real.log_lt_log (by exact_mod_cast Nat.dist_pos_of_ne hxy)
    (by exact_mod_cast dist_lt_sum hx hy)).le

theorem sum_neg_weight {S : Finset ℕ} {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y)
    (hs : (x + y).primeFactors ⊆ S) :
    ∑ p ∈ S, max (-weight p x y) 0 = Real.log (pairNum x y : ℝ) := by
  have ha : x + y ≠ 0 := (add_pos hx hy).ne'
  have hd := (Nat.dist_pos_of_ne hxy).ne'
  simp_rw [weight_eq_sub, neg_sub, logFactor_div_gcd ha hd]
  exact sum_logFactor ((Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) ha).trans hs)

theorem abs_weight_le_num {p x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    |weight p x y| ≤ Real.log (pairNum x y : ℝ) := by
  have ha : 0 < x + y := add_pos hx hy
  have hd := Nat.dist_pos_of_ne hxy
  rw [weight_eq_sub, abs_le', neg_sub]
  constructor
  · apply logFactor_sub_le_log hp hd ha
    rw [pairNum, Nat.gcd_comm (Nat.dist x y) (x + y)]
    exact Nat.div_le_div_right (dist_lt_sum hx hy).le
  · exact logFactor_sub_le_log hp ha hd le_rfl

end Erdos126
