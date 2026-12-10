import Submission.Common

/-! A shared prime-power divisor of two sums with the same anchor forces negative excess
between the partners when its exponent exceeds the valuation of twice the anchor. -/

namespace Erdos126Aux

/-- Two distinct partners with weight at least `t > 0` have weighted excess at most `-t`. -/
theorem excess_neg_of_wt {p a x y : ℕ} {t : ℝ} (hp : p.Prime) (ha : 0 < a)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (ht : 0 < t)
    (h1 : t ≤ wt p a x) (h2 : t ≤ wt p a y) : excess p x y * Real.log p ≤ -t := by
  let e := (2 * a).factorization p
  let k := min ((a + x).factorization p) ((a + y).factorization p)
  have hmin : t ≤ ((k - e : ℕ) : ℝ) * Real.log p := by
    rcases le_total ((a + x).factorization p) ((a + y).factorization p) with h | h
    · simpa only [k, min_eq_left h, e, wt] using h1
    · simpa only [k, min_eq_right h, e, wt] using h2
  have hek : e < k := by
    by_contra! hk
    have hzero : t ≤ 0 := by simpa [Nat.sub_eq_zero_of_le hk] using hmin
    exact (not_le_of_gt ht) hzero
  have hax : p ^ k ∣ a + x := (hp.pow_dvd_iff_le_factorization (add_pos ha hx).ne').2
    (min_le_left ..)
  have hay : p ^ k ∣ a + y := (hp.pow_dvd_iff_le_factorization (add_pos ha hy).ne').2
    (min_le_right ..)
  have hdist : k ≤ (Nat.dist x y).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hxy).ne').1
    rw [← Nat.dist_add_add_left a x y]
    exact Nat.dvd_add (Nat.dvd_sub hax hay) (Nat.dvd_sub hay hax)
  -- Modulo every `p ^ j` through level `k`, the sum is congruent to `-2a`.
  have hsum : p ^ k ∣ (x + y) + 2 * a := by
    rw [show (x + y) + 2 * a = (a + x) + (a + y) by omega]
    exact Nat.dvd_add hax hay
  have hlevels (j : ℕ) (hj : j ≤ k) : j ≤ (x + y).factorization p ↔ j ≤ e := by
    change _ ↔ j ≤ (2 * a).factorization p
    rw [← hp.pow_dvd_iff_le_factorization (add_pos hx hy).ne',
      ← hp.pow_dvd_iff_le_factorization (show 2 * a ≠ 0 by omega)]
    have hjSum := (pow_dvd_pow p hj).trans hsum
    exact ⟨fun h => (Nat.dvd_add_iff_right h).2 hjSum, fun h => (Nat.dvd_add_iff_left h).2 hjSum⟩
  have hval : (x + y).factorization p = e := by
    have hlo := (hlevels e hek.le).2 le_rfl
    have hhi := (hlevels (e + 1) hek).1
    omega
  have hdist' : (k : ℝ) ≤ ((Nat.dist x y).factorization p : ℝ) := by exact_mod_cast hdist
  calc
    excess p x y * Real.log p ≤ -((k - e : ℕ) : ℝ) * Real.log p := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
      rw [excess, hval, Nat.cast_sub hek.le]
      linarith
    _ ≤ -t := by simpa only [neg_mul] using neg_le_neg hmin

end Erdos126Aux
