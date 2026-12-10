import Submission.Basic

namespace Erdos126Aux

/-- Compute the gcd valuation using `m` and `m + n` instead of `m` and `n`. -/
private lemma gcd_val_min_sum {p m n : ℕ} (hm : 0 < m) :
    (m.gcd n).factorization p = min (m.factorization p) ((m + n).factorization p) := by
  rw [← Nat.gcd_self_add_right m n,
    Nat.factorization_gcd hm.ne' (show m + n ≠ 0 by omega), Finsupp.inf_apply]

/-- A positive level of the primitive sum lifts by the valuation of the anchor. -/
private lemma pow_dvd_sum_of_prim_level {p a z d : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hd : 0 < d) (hz : d ≤ (primSum a z).factorization p) :
    p ^ (a.factorization p + d) ∣ a + z := by
  have hg := Nat.dvd_add (Nat.gcd_dvd_left a z) (Nat.gcd_dvd_right a z)
  rw [primSum, Nat.factorization_div hg, Finsupp.tsub_apply, gcd_val_min_sum ha] at hz
  apply (hp.pow_dvd_iff_le_factorization (show a + z ≠ 0 by omega)).2
  omega

/-- When the sum has higher valuation than one summand, the summands have equal valuation. -/
private lemma val_eq_of_lt_sum {p m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hlt : m.factorization p < (m + n).factorization p) :
    n.factorization p = m.factorization p := by
  have he := gcd_val_min_sum (p := p) (n := m) hn
  rw [Nat.gcd_comm n m, add_comm n m, gcd_val_min_sum hm] at he
  omega

/-- Two positive weights at the same anchor force energy at least their minimum. -/
theorem mirror_energy {p a x y : ℕ} (hp : p.Prime) (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (hw1 : 0 < weight p a x) (hw2 : 0 < weight p a y) :
    min (weight p a x) (weight p a y) ≤ energy p x y := by
  let s := a.factorization p
  let d := min ((primSum a x).factorization p) ((primSum a y).factorization p)
  have hpos (z : ℕ) (hw : 0 < weight p a z) :
      (2 : ℕ).factorization p < (primSum a z).factorization p := by
    apply lt_of_not_ge
    intro hle
    simp [weight, Nat.sub_eq_zero_of_le hle] at hw
  have hd : (2 : ℕ).factorization p < d := lt_min (hpos x hw1) (hpos y hw2)
  have hax : p ^ (s + d) ∣ a + x := pow_dvd_sum_of_prim_level hp ha (by omega) (min_le_left _ _)
  have hay : p ^ (s + d) ∣ a + y := pow_dvd_sum_of_prim_level hp ha (by omega) (min_le_right _ _)
  have hdist : s + d ≤ (Nat.dist x y).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hxy).ne').1
    rw [← Nat.dist_add_add_left a x y, Nat.dist]
    exact Nat.dvd_add (Nat.dvd_sub hax hay) (Nat.dvd_sub hay hax)
  -- The two anchor sums add to `2*a + (x+y)`, of strictly higher valuation than `2*a`.
  have htotal : s + d ≤ (2 * a + (x + y)).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization (show 2 * a + (x + y) ≠ 0 by omega)).1
    rw [show 2 * a + (x + y) = (a + x) + (a + y) by omega]
    exact Nat.dvd_add hax hay
  have h2a : (2 * a).factorization p = s + (2 : ℕ).factorization p := by
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) ha.ne', Finsupp.add_apply]
    exact add_comm _ _
  have hsum := val_eq_of_lt_sum (p := p) (m := 2 * a) (n := x + y) (by omega) (by omega) (by omega)
  have hbound : min ((primSum a x).factorization p - (2 : ℕ).factorization p)
      ((primSum a y).factorization p - (2 : ℕ).factorization p) +
        (x + y).factorization p ≤ (Nat.dist x y).factorization p := by
    dsimp only [d] at hdist hd
    omega
  unfold weight energy
  rw [← min_mul_of_nonneg _ _ (Real.log_natCast_nonneg p)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg p)
  rw [← Nat.cast_min, le_sub_iff_add_le]
  exact_mod_cast hbound

end Erdos126Aux
