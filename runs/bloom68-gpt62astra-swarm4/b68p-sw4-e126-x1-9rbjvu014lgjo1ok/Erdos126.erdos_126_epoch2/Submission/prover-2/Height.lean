import FormalConjecturesUtil

/-! Projective heights of positive natural numbers and the unequal-valuation mass. -/

namespace Erdos126

noncomputable def ht (a b : ℕ) : ℝ :=
  Real.log (a / a.gcd b : ℕ) + Real.log (b / a.gcd b : ℕ)

noncomputable def uMass (a b : ℕ) : ℝ := Real.log ((a+b) / (a+b).gcd (Nat.dist a b) : ℕ)

lemma ht_nonneg (a b : ℕ) : 0 ≤ ht a b :=
  add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

lemma ht_comm (a b : ℕ) : ht a b = ht b a := by
  unfold ht
  rw [Nat.gcd_comm b a, add_comm]

@[simp] lemma ht_self (a : ℕ) : ht a a = 0 := by
  by_cases ha : a = 0
  · simp [ht, ha]
  · simp [ht, Nat.div_self (Nat.pos_of_ne_zero ha)]

private lemma ht_prod_gt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    1 < a / a.gcd b * (b / a.gcd b) := by
  have harp := Nat.div_gcd_pos_of_pos_left b ha
  have hbrp := Nat.div_gcd_pos_of_pos_right a hb
  have had := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hbd := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  by_contra! h
  have h1 : a / a.gcd b = 1 := by nlinarith
  have h2 : b / a.gcd b = 1 := by nlinarith
  rw [h1, one_mul] at had
  rw [h2, one_mul] at hbd
  exact hab (had.symm.trans hbd)

lemma ht_eq_log_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ht a b = Real.log (↑(a / a.gcd b * (b / a.gcd b)) : ℝ) := by
  have h1 := Nat.div_gcd_pos_of_pos_left b ha
  have h2 := Nat.div_gcd_pos_of_pos_right a hb
  rw [ht, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

lemma ht_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : 0 < ht a b := by
  rw [ht_eq_log_mul ha hb]
  exact Real.log_pos (by exact_mod_cast ht_prod_gt ha hb hab)

lemma ht_eq_log_sub {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ht a b = Real.log a + Real.log b - 2 * Real.log (a.gcd b) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  rw [ht, Nat.cast_div (Nat.gcd_dvd_left a b) (by positivity),
    Nat.cast_div (Nat.gcd_dvd_right a b) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
  ring

lemma ht_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ht a c ≤ ht a b + ht b c := by
  have h1 := Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left b c)
  have h2 := Nat.mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right b c)
  rw [mul_comm a b] at h1
  have hdvd := Nat.dvd_gcd h1 h2
  rw [Nat.gcd_mul_left] at hdvd
  have hab := Nat.gcd_pos_of_pos_left b ha
  have hbc := Nat.gcd_pos_of_pos_left c hb
  have hac := Nat.gcd_pos_of_pos_left c ha
  have hl : Real.log ((a.gcd b:ℝ) * (b.gcd c:ℝ)) ≤ Real.log ((b:ℝ) * (a.gcd c:ℝ)) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hb hac) hdvd
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at hl
  rw [ht_eq_log_sub ha hc, ht_eq_log_sub ha hb, ht_eq_log_sub hb hc]
  linarith

lemma gcd_sum_dist_dvd (a b : ℕ) : (a+b).gcd (a.dist b) ∣ 2 * a.gcd b := by
  wlog hab : a ≤ b generalizing a b
  · simpa [add_comm b a, Nat.dist_comm b a, Nat.gcd_comm b a] using this b a (by omega)
  rw [Nat.dist_eq_sub_of_le hab]
  have hd1 := (a+b).gcd_dvd_left (b-a)
  have hd2 := (a+b).gcd_dvd_right (b-a)
  have hd3 := Nat.dvd_sub hd1 hd2
  have hd4 := dvd_add hd1 hd2
  rw [show a+b - (b-a) = 2*a by omega] at hd3
  rw [show a+b + (b-a) = 2*b by omega] at hd4
  simpa only [Nat.gcd_mul_left] using Nat.dvd_gcd hd3 hd4

lemma gcd_dvd_gcd_sum_dist (a b : ℕ) : a.gcd b ∣ (a+b).gcd (a.dist b) := by
  have hd1 := a.gcd_dvd_left b
  have hd2 := a.gcd_dvd_right b
  exact Nat.dvd_gcd (dvd_add hd1 hd2) (Nat.dvd_add (Nat.dvd_sub hd1 hd2) (Nat.dvd_sub hd2 hd1))

lemma half_ht_le_uMass {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (_hab : a ≠ b) :
    ht a b / 2 ≤ uMass a b := by
  let d := (a + b).gcd (a.dist b)
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdg : d ≤ 2*g := Nat.le_of_dvd (by positivity) (gcd_sum_dist_dvd a b)
  have aa := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have bb := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have ss := Nat.div_mul_cancel (Nat.gcd_dvd_left (a+b) (a.dist b))
  change (a / g)*g = a at aa
  change (b / g)*g = b at bb
  change ((a+b)/d)*d = a+b at ss
  have h1 : (a/g+b/g)*g ≤ 2*((a+b)/d)*g := by
    calc _ = a+b := by rw [add_mul, aa, bb]
         _ = _ := ss.symm
         _ ≤ ((a+b)/d)*(2*g) := Nat.mul_le_mul_left _ hdg
         _ = _ := by ring
  have h2 : a/g+b/g ≤ 2*((a+b)/d) := Nat.le_of_mul_le_mul_right h1 hg
  have h3 : (a/g)*(b/g) ≤ ((a+b)/d)^2 := by
    have h4 : ((a/g:ℕ):ℝ) + ((b/g:ℕ):ℝ) ≤ 2*((((a+b)/d:ℕ):ℝ)) := by exact_mod_cast h2
    have h6 := sq_le_sq₀ (by positivity : 0 ≤ ((a/g:ℕ):ℝ)+((b/g:ℕ):ℝ)) (by positivity : 0 ≤ 2*((((a+b)/d:ℕ):ℝ)))
    have h5 := h6.mpr h4
    have h7 : ((a/g:ℕ):ℝ)*((b/g:ℕ):ℝ) ≤ ((((a+b)/d:ℕ):ℝ))^2 := by
      nlinarith [sq_nonneg (((a/g:ℕ):ℝ)-((b/g:ℕ):ℝ))]
    exact_mod_cast h7
  rw [ht_eq_log_mul ha hb]
  have hx := Nat.div_gcd_pos_of_pos_left b ha
  have hy := Nat.div_gcd_pos_of_pos_right a hb
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < ↑(a/g * (b/g)))
    (show (↑(a/g*(b/g)) : ℝ) ≤ ↑(((a+b)/d)^2) by exact_mod_cast h3)
  rw [Nat.cast_pow, Real.log_pow] at hlog
  change _ ≤ Real.log (↑((a+b)/d):ℝ)
  dsimp only [g,d] at hlog ⊢
  norm_num at hlog
  rw [Nat.cast_mul]
  linarith

lemma log_sum_div_gcd_le_two_ht {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.log (((a+b)/a.gcd b : ℕ) : ℝ) ≤ 2 * ht a b := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have aa : (a/g)*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have bb : (b/g)*g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have h2 : (a+b)/g = a/g+b/g := by
    conv_lhs => rw [← aa, ← bb, ← add_mul, Nat.mul_div_cancel _ hg]
  have hx : 0 < a/g := Nat.div_gcd_pos_of_pos_left b ha
  have hy : 0 < b/g := Nat.div_gcd_pos_of_pos_right a hb
  have hxy : 1 < (a/g)*(b/g) := ht_prod_gt ha hb hab
  have h3 : a/g+b/g ≤ ((a/g)*(b/g))^2 := by
    have hx' : a/g ≤ (a/g)*(b/g) := Nat.le_mul_of_pos_right _ hy
    have hy' : b/g ≤ (a/g)*(b/g) := Nat.le_mul_of_pos_left _ hx
    nlinarith [Nat.mul_le_mul_left ((a/g)*(b/g)) (show 2 ≤ a/g*(b/g) by omega)]
  have h4 := h2.le.trans h3
  rw [ht_eq_log_mul ha hb]
  have hxg : 0 < (a+b)/g := by omega
  change Real.log (↑((a+b)/g):ℝ) ≤ 2 * Real.log (↑((a/g)*(b/g)):ℝ)
  calc _ ≤ Real.log (↑(((a/g)*(b/g))^2) : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast h4)
       _ = _ := by rw [Nat.cast_pow, Real.log_pow]; norm_num

lemma uMass_le_two_ht {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    uMass a b ≤ 2 * ht a b := by
  let d := (a + b).gcd (a.dist b)
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdg : g ≤ d := Nat.le_of_dvd hd (gcd_dvd_gcd_sum_dist a b)
  have h1 : (a+b)/d ≤ (a+b)/g := Nat.div_le_div_left hdg hg
  have hxg : 0 < (a+b)/d := Nat.div_gcd_pos_of_pos_left _ (by omega)
  exact (Real.log_le_log (by exact_mod_cast hxg) (show (↑((a+b)/d):ℝ) ≤ ↑((a+b)/g) by exact_mod_cast h1)).trans
    (log_sum_div_gcd_le_two_ht ha hb hab)

end Erdos126
