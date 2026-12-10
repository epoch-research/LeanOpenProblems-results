import Submission.HeightBase

/-! Positive weights relative to a common point force a negative weight between the two points. -/

namespace Erdos126Aux

/-- Any prime power common to the shifted sums divides the unshifted distance. -/
private lemma min_sum_val_le_dist_val {p z u v : ℕ} (hp : Nat.Prime p) (hz : 0 < z)
    (huv : u ≠ v) : min ((z + u).factorization p) ((z + v).factorization p) ≤
      (Nat.dist u v).factorization p := by
  let k := min ((z + u).factorization p) ((z + v).factorization p)
  have hu : p ^ k ∣ z + u :=
    (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_left _ _)
  have hv : p ^ k ∣ z + v :=
    (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_right _ _)
  apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne huv).ne').1
  rw [← Nat.dist_add_add_left z u v]
  exact Nat.dvd_add (Nat.dvd_sub hu hv) (Nat.dvd_sub hv hu)

/-- Two distinct points of weight at least `t > 0` from `a` repel at level `t`. -/
theorem repel {a p x y : ℕ} {t : ℝ} (hp : Nat.Prime p) (ha : 0 < a) (hx : 0 < x)
    (hy : 0 < y) (hxy : x ≠ y) (ht : 0 < t) (hwx : t ≤ weight p a x)
    (hwy : t ≤ weight p a y) : weight p x y ≤ -t := by
  wlog horder : (a + x).factorization p ≤ (a + y).factorization p generalizing x y with ih
  · rw [weight_comm p x y]
    exact ih (x := y) (y := x) hy hx hxy.symm hwy hwx (le_of_not_ge horder)
  have hax : a ≠ x := by
    rintro rfl
    rw [weight_self] at hwx
    exact ht.not_ge hwx
  rw [weight, if_neg hax] at hwx
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlt : (Nat.dist a x).factorization p < (a + x).factorization p := by
    exact_mod_cast sub_pos.mp ((mul_pos_iff_of_pos_right hlog).mp (ht.trans_le hwx))
  -- The common power in a+x and a+y gives a lower bound at dist x y.
  have hdist := min_sum_val_le_dist_val hp ha hxy
  rw [min_eq_left horder] at hdist
  -- Applied to y+a and y+x, the bound must come from y+x since v(y+a) > v(dist a x).
  have hmin := min_sum_val_le_dist_val hp hy hax
  rw [Nat.add_comm y a, Nat.add_comm y x, min_le_iff] at hmin
  have hsum := hmin.resolve_left (not_le_of_gt (hlt.trans_le horder))
  refine le_trans ?_ (neg_le_neg hwx)
  rw [weight, if_neg hxy, ← neg_mul, neg_sub]
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub (Nat.cast_le.mpr hsum) (Nat.cast_le.mpr hdist)) hlog.le

end Erdos126Aux
