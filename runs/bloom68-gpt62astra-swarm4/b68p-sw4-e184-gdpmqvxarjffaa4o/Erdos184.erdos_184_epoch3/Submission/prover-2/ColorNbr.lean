import Submission.DenseAPI

/-! # A finite lower-tail estimate for color counts -/

namespace Erdos184.Dense

variable {V : Type*} [Fintype V]

private lemma palette_card : Fintype.card Palette = 6 := by
  norm_num [Palette, Fintype.card_prod]

private lemma sum_half_weight (a : Palette) :
    (∑ b : Palette, if b = a then (1 / 2 : ℝ) else 1) = 11 / 2 := by
  classical
  calc
    _ = ∑ b : Palette, ((1 : ℝ) - if b = a then 1 / 2 else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> norm_num
    _ = _ := by norm_num [Finset.sum_sub_distrib, palette_card]

open scoped Classical in
/-- For a uniform coloring the generating function at `1/2` factors over the vertices. -/
private lemma colorIn_half_moment (s : Finset V) (a : Palette) :
    (∑ c : V → Palette, (1 / 2 : ℝ) ^ (colorIn s c a).card) / Fintype.card (V → Palette) =
      (11 / 12 : ℝ) ^ s.card := by
  classical
  let w (v : V) (b : Palette) : ℝ := if v ∈ s then (if b = a then 1 / 2 else 1) else 1
  have prod_w (c : V → Palette) : ∏ v, w v (c v) = (1 / 2 : ℝ) ^ (colorIn s c a).card := by
    simp only [w, Finset.prod_ite_mem_eq]
    rw [← Finset.prod_filter, Finset.prod_const, colorIn]
  have mean_w (v : V) : (∑ b, w v b) / Fintype.card Palette =
      if v ∈ s then (11 / 12 : ℝ) else 1 := by
    by_cases hv : v ∈ s <;> norm_num [w, hv, sum_half_weight, palette_card]
  calc
    _ = (∏ v : V, ∑ b, w v b) / Fintype.card (V → Palette) := by
      simp only [Fintype.prod_sum, prod_w]
    _ = ∏ v : V, ((∑ b, w v b) / Fintype.card Palette) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
        Nat.cast_pow]
    _ = _ := by simp only [mean_w, Fintype.prod_ite_mem, Finset.prod_const]

/-- Cubic decay follows from Bernoulli's inequality and `(1111/1200) * (101/100)^3 ≤ 1`. -/
private lemma color_geom_le (n : ℕ) (hn : 0 < n) :
    (1111 / 1200 : ℝ) ^ n ≤ (10 ^ 12 : ℝ) / (n : ℝ) ^ 3 := by
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 3)).2
  have hb := one_add_mul_le_pow (a := (1 / 100 : ℝ)) (by norm_num) n
  norm_num at hb
  have h : (n : ℝ) ≤ 100 * (101 / 100 : ℝ) ^ n := by linarith
  calc
    _ ≤ (1111 / 1200 : ℝ) ^ n * (100 * (101 / 100 : ℝ) ^ n) ^ 3 := by gcongr
    _ = 100 ^ 3 * ((1111 / 1200 : ℝ) * (101 / 100 : ℝ) ^ 3) ^ n := by
      simp only [mul_pow, ← pow_mul]
      rw [Nat.mul_comm n 3]; ring
    _ ≤ (100 : ℝ) ^ 3 * 1 := by
      exact mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
    _ ≤ _ := by norm_num

/-- Fewer than one vertex in a hundred of a specified color has probability at most
`10^12 / |s|^3` under the uniform distribution on all colorings. -/
theorem colorIn_tail (s : Finset V) (a : Palette) (hs : 0 < s.card) :
    frac (fun c => 100 * (colorIn s c a).card < s.card) ≤ (10 ^ 12 : ℝ) / (s.card : ℝ) ^ 3 := by
  classical
  calc
    _ ≤ (∑ c : V → Palette, (101 / 100 : ℝ) ^ s.card * (1 / 2 : ℝ) ^ (colorIn s c a).card) /
        Fintype.card (V → Palette) := by
      unfold frac
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [Finset.natCast_card_filter]
      refine Finset.sum_le_sum (fun c _ => ?_)
      -- On the bad event, `(101/100)^|s| / 2^X` majorizes the indicator.
      split_ifs with hc
      · rw [one_div, inv_pow, ← div_eq_mul_inv]
        apply (one_le_div (by positivity)).2
        calc
          _ ≤ ((101 / 100 : ℝ) ^ 100) ^ (colorIn s c a).card :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ = (101 / 100 : ℝ) ^ (100 * (colorIn s c a).card) := (pow_mul _ _ _).symm
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (le_of_lt hc)
      · positivity
    _ = (1111 / 1200 : ℝ) ^ s.card := by
      rw [← Finset.mul_sum, mul_div_assoc, colorIn_half_moment, ← mul_pow]; norm_num
    _ ≤ _ := color_geom_le _ hs

end Erdos184.Dense
