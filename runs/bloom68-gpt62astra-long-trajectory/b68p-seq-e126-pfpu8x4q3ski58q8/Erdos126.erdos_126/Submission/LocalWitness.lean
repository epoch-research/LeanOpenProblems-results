import Submission.PairDefs

/-! # Pairs witnessing a negative weight at the same prime -/

namespace Erdos126

/-- A prime power common to two distinct naturals divides their distance. -/
theorem min_factorization_le_factorization_dist {p u v : ℕ} (hp : p.Prime) (huv : u ≠ v) :
    min (u.factorization p) (v.factorization p) ≤ (Nat.dist u v).factorization p := by
  let k := min (u.factorization p) (v.factorization p)
  have hu : p ^ k ∣ u := (pow_dvd_pow p (min_le_left ..)).trans (Nat.ordProj_dvd u p)
  have hv : p ^ k ∣ v := (pow_dvd_pow p (min_le_right ..)).trans (Nat.ordProj_dvd v p)
  apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne huv).ne').mp
  exact dvd_add (Nat.dvd_sub hu hv) (Nat.dvd_sub hv hu)

private lemma delta_same_side {p a x y : ℕ} (hp : p.Prime)
    (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y)
    (hdx : delta p a x < 0) (hdy : delta p a y < 0) :
    min (-delta p a x) (-delta p a y) ≤ delta p x y := by
  have translated (u v c : ℕ) (huv : u ≠ v) :
      min ((u + c).factorization p) ((v + c).factorization p) ≤
        (Nat.dist u v).factorization p := by
    simpa only [Nat.dist_add_add_right] using
      (min_factorization_le_factorization_dist (u := u + c) (v := v + c) hp (by omega))
  -- If vₚ(a+x) ≤ vₚ(a+y), the first comparison bounds vₚ(x+y) by
  -- vₚ(|a-x|), and the third bounds vₚ(|x-y|) below by vₚ(a+x).
  -- In the other order, use the second comparison instead of the first.
  have h₁ := translated a x y hax
  have h₂ := translated a y x hay
  have h₃ := translated x y a hxy
  rw [Nat.add_comm y x] at h₂
  rw [Nat.add_comm x a, Nat.add_comm y a] at h₃
  unfold delta at hdx hdy ⊢
  omega

-- The public API includes positivity of the inputs; the argument only needs distinctness.
set_option linter.unusedVariables false in
/-- Two distinct negative witnesses at `a` have a positive mutual weight of at
least the same threshold. -/
theorem weight_same_side {p a x y : ℕ} (hp : p.Prime) (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y) {T : ℝ} (hT : 0 < T)
    (hwx : T ≤ -weight p a x) (hwy : T ≤ -weight p a y) : T ≤ weight p x y := by
  have hl := Real.log_natCast_nonneg p
  have neg_delta {b : ℕ} (hb : T ≤ -weight p a b) : delta p a b < 0 := by
    have hm : (delta p a b : ℝ) * Real.log (p : ℝ) < 0 := neg_pos.mp (hT.trans_le hb)
    exact_mod_cast neg_of_mul_neg_left hm hl
  have hd := delta_same_side hp hax hay hxy (neg_delta hwx) (neg_delta hwy)
  calc
    T ≤ min (-weight p a x) (-weight p a y) := le_min hwx hwy
    _ = ((min (-delta p a x) (-delta p a y) : ℤ) : ℝ) * Real.log (p : ℝ) := by
      simp only [weight, Int.cast_min, Int.cast_neg, min_mul_of_nonneg _ _ hl, neg_mul]
    _ ≤ weight p x y := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hl

end Erdos126
