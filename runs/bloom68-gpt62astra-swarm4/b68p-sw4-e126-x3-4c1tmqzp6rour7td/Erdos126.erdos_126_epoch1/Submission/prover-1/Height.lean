import FormalConjecturesUtil

/-! # The projective height between two positive integers

Taking the logarithmic height of the rational number `a/b` removes any common
factor of `a` and `b`.  This height satisfies a triangle inequality and hence
allows the local estimates to be based at a single, typical element of the set.
-/

open Filter

namespace Erdos126

noncomputable def hdist (a b : ℕ) : ℝ :=
  Real.log (max a b : ℕ) - Real.log (Nat.gcd a b)

@[simp] theorem hdist_self (a : ℕ) : hdist a a = 0 := by simp [hdist]

theorem hdist_comm (a b : ℕ) : hdist a b = hdist b a := by
  dsimp [hdist]
  rw [max_comm a b, Nat.gcd_comm]

theorem hdist_nonneg {a b : ℕ} (ha : 0 < a) : 0 ≤ hdist a b := by
  apply sub_nonneg.mpr
  apply Real.log_le_log (by exact_mod_cast Nat.gcd_pos_of_pos_left b ha)
  exact_mod_cast (Nat.gcd_le_left b ha).trans (le_max_left a b)

private lemma log_mul_nat_le {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * b ≤ c * d) : Real.log a + Real.log b ≤ Real.log c + Real.log d := by
  have h' : Real.log ((a : ℝ) * b) ≤ Real.log ((c : ℝ) * d) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  simpa [Real.log_mul (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hb.ne'),
    Real.log_mul (Nat.cast_ne_zero.mpr hc.ne') (Nat.cast_ne_zero.mpr hd.ne')] using h'

theorem hdist_triangle {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    hdist a b ≤ hdist a r + hdist b r := by
  have hmax : max a b * r ≤ max a r * max b r := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, mul_comm b r]
      exact Nat.mul_le_mul (le_max_right a r) (le_max_left b r)
    · rw [max_eq_left hba]
      exact Nat.mul_le_mul (le_max_left a r) (le_max_right b r)
  have h₁ := log_mul_nat_le (lt_max_of_lt_left ha) hr
    (lt_max_of_lt_left ha) (lt_max_of_lt_left hb) hmax
  have g₁ := Nat.gcd_pos_of_pos_left b ha
  have g₂ := Nat.gcd_pos_of_pos_left r ha
  have g₃ := Nat.gcd_pos_of_pos_left r hb
  have hd : a.gcd r * b.gcd r ∣ a.gcd b * r := by
    rw [← Nat.gcd_mul_lcm (a.gcd r) (b.gcd r)]
    exact Nat.mul_dvd_mul
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left a r))
        ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left b r)))
      (Nat.lcm_dvd (Nat.gcd_dvd_right a r) (Nat.gcd_dvd_right b r))
  have h₂ := log_mul_nat_le g₂ g₃ g₁ hr (Nat.le_of_dvd (Nat.mul_pos g₁ hr) hd)
  unfold hdist
  linarith

/-- Pick a basepoint with at most average total height. -/
theorem exists_height_pivot (A : Finset ℕ) (hA : A.Nonempty) :
    ∃ r ∈ A, (A.card : ℝ) * (∑ a ∈ A, hdist a r) ≤
      ∑ ab ∈ A.offDiag, hdist ab.1 ab.2 := by
  obtain ⟨r, hr, hm⟩ := A.exists_min_image (fun z => ∑ a ∈ A, hdist a z) hA
  refine ⟨r, hr, ?_⟩
  calc
    _ = ∑ _b ∈ A, ∑ a ∈ A, hdist a r := by simp
    _ ≤ ∑ b ∈ A, ∑ a ∈ A, hdist a b := Finset.sum_le_sum hm
    _ = ∑ ab ∈ A ×ˢ A, hdist ab.1 ab.2 :=
      (Finset.sum_product_right A A (fun ab => hdist ab.1 ab.2)).symm
    _ = _ := by
      rw [← A.diag_union_offDiag, Finset.sum_union A.disjoint_diag_offDiag]
      suffices h : ∑ ab ∈ A.diag, hdist ab.1 ab.2 = 0 by rw [h, zero_add]
      apply Finset.sum_eq_zero
      intro ab hab
      rw [(Finset.mem_diag.mp hab).2, hdist_self]

private lemma reduced_pos_ne {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    0 < a / a.gcd b ∧ 0 < b / a.gcd b ∧ a / a.gcd b ≠ b / a.gcd b := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  refine ⟨Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) hg,
    Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _)) hg, ?_⟩
  intro h
  exact hab <| calc
    a = a / a.gcd b * a.gcd b := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    _ = b := by rw [h, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]

theorem hdist_ge_log_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.log 2 ≤ hdist a b := by
  obtain ⟨h₁, h₂, hne⟩ := reduced_pos_ne ha hb hab
  have hmax : 2 ≤ max (a / a.gcd b) (b / a.gcd b) := by omega
  have hm : 2 * a.gcd b ≤ max a b := by
    have h := Nat.mul_le_mul_right (a.gcd b) hmax
    simpa only [max_mul_of_nonneg _ _ (Nat.zero_le _), Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
      Nat.div_mul_cancel (Nat.gcd_dvd_right a b)] using h
  have h := log_mul_nat_le (by decide : 0 < 2) (Nat.gcd_pos_of_pos_left b ha)
    (lt_max_of_lt_left ha) (by decide : 0 < 1) (by simpa using hm)
  simp only [Nat.cast_ofNat, Nat.cast_one, Real.log_one, add_zero] at h
  dsimp [hdist]
  linarith

theorem addlog_sub_gcd_ge_log_three {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.log 3 ≤ Real.log (a + b : ℕ) - Real.log (a.gcd b) := by
  obtain ⟨h₁, h₂, hne⟩ := reduced_pos_ne ha hb hab
  have hsum : 3 ≤ a / a.gcd b + b / a.gcd b := by omega
  have hm : 3 * a.gcd b ≤ a + b := by
    simpa only [Nat.add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
      Nat.div_mul_cancel (Nat.gcd_dvd_right a b)] using Nat.mul_le_mul_right (a.gcd b) hsum
  have h := log_mul_nat_le (by decide : 0 < 3) (Nat.gcd_pos_of_pos_left b ha)
    (by omega : 0 < a + b) (by decide : 0 < 1) (by simpa using hm)
  simp only [Nat.cast_ofNat, Nat.cast_one, Real.log_one, add_zero] at h
  linarith

private lemma log_nat_div_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : n ∣ m) :
    Real.log (m / n : ℕ) = Real.log m - Real.log n := by
  rw [Nat.cast_div h (Nat.cast_ne_zero.mpr hn.ne'),
    Real.log_div (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hn.ne')]

lemma log_plus_eq_sub {a b : ℕ} (ha : 0 < a) :
    Real.log ((a + b) / a.gcd b : ℕ) = Real.log (a + b : ℕ) - Real.log (a.gcd b) :=
  log_nat_div_eq (by omega) (Nat.gcd_pos_of_pos_left b ha)
    (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))

lemma log_plus_le_height {a b : ℕ} (ha : 0 < a) :
    Real.log ((a + b) / a.gcd b : ℕ) ≤ hdist a b + Real.log 2 := by
  rw [log_plus_eq_sub ha, hdist]
  have h : a + b ≤ max a b * 2 := by omega
  have hk := log_mul_nat_le (by omega : 0 < a + b) (by decide : 0 < 1)
    (lt_max_of_lt_left ha) (by decide : 0 < 2) (by simpa using h)
  simp only [Nat.cast_ofNat, Nat.cast_one, Real.log_one, add_zero] at hk
  linarith

lemma log_minus_le_height {a b : ℕ} (ha : 0 < a) (hab : a ≠ b) :
    Real.log (Nat.dist a b / a.gcd b : ℕ) ≤ hdist a b := by
  have hdistpos := Nat.dist_pos_of_ne hab
  have hg := Nat.gcd_pos_of_pos_left b ha
  rw [log_nat_div_eq hdistpos hg, hdist]
  · apply sub_le_sub_right
    apply Real.log_le_log (by exact_mod_cast hdistpos)
    exact_mod_cast (Nat.dist_eq_max_sub_min (i := a) (j := b)).le.trans (Nat.sub_le ..)
  · rcases le_total a b with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    · rw [Nat.dist_eq_sub_of_le_right h]
      exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

/-- Removing the unavoidable first common 2-adic unit bit costs at most
half of the normalized plus-height, in terms of the projective distance. -/
lemma half_height_le_log_plus_sub {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    hdist a b / 2 ≤ Real.log ((a + b) / a.gcd b : ℕ) - Real.log 2 := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hm : 0 < max a b := lt_max_of_lt_left ha
  have hsmall : max a b * a.gcd b ≤ a * b := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, mul_comm b _]
      exact Nat.mul_le_mul_right b (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _))
    · rw [max_eq_left hba]
      exact Nat.mul_le_mul_left a (Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _))
  have hsmall' : (max a b : ℕ) * (a.gcd b : ℝ) ≤ (a : ℝ) * b := by exact_mod_cast hsmall
  have hquad : (2 : ℝ)^2 * (max a b : ℕ) * (a.gcd b : ℝ) ≤ ((a + b : ℕ) : ℝ)^2 := by
    simp only [Nat.cast_add]
    nlinarith [sq_nonneg ((a:ℝ) - b)]
  have h := Real.log_le_log (x := (2:ℝ)^2 * (max a b : ℕ) * (a.gcd b : ℝ))
    (by positivity) hquad
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
  norm_cast at h
  rw [log_plus_eq_sub ha, hdist]
  linarith

/-- The n log 2 term in the cost of the diagonal is dominated by the
average of pairwise distances; distinct points have distance at least log 2. -/
theorem sum_height_ge_card_sq_log_two (A : Finset ℕ) (hcard : 2 ≤ A.card)
    (hpos : ∀ a ∈ A, 0 < a) :
    (A.card : ℝ)^2 * Real.log 2 ≤ 2 * (∑ ab ∈ A.offDiag, hdist ab.1 ab.2) := by
  have hcard' : (2:ℝ) ≤ A.card := by exact_mod_cast hcard
  have hOD : (A.offDiag.card : ℝ) = (A.card : ℝ)^2 - A.card := by
    have hcard_mul : A.card ≤ A.card * A.card :=
      Nat.le_mul_of_pos_left _ (by omega)
    simp only [Finset.offDiag_card, Nat.cast_sub hcard_mul, Nat.cast_mul, sq]
  have h₂ : ∑ _ab ∈ A.offDiag, Real.log 2 ≤ ∑ ab ∈ A.offDiag, hdist ab.1 ab.2 := by
    refine Finset.sum_le_sum fun ab hab => ?_
    have hmem := Finset.mem_offDiag.mp hab
    exact hdist_ge_log_two (hpos _ hmem.1) (hpos _ hmem.2.1) hmem.2.2
  simp only [Finset.sum_const, nsmul_eq_mul, hOD] at h₂
  have hsq : (A.card : ℝ)^2 ≤ 2 * ((A.card : ℝ)^2 - A.card) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcard') (Nat.cast_nonneg A.card : (0:ℝ) ≤ A.card)]
  have := mul_le_mul_of_nonneg_right hsq (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith

theorem exists_height_pivot_with_diag (A : Finset ℕ) (hcard : 2 ≤ A.card)
    (hpos : ∀ a ∈ A, 0 < a) :
    ∃ r ∈ A, (A.card : ℝ) * (∑ a ∈ A, (2 * hdist a r + Real.log 2)) ≤
      4 * (∑ ab ∈ A.offDiag, hdist ab.1 ab.2) := by
  obtain ⟨r,hr, h₁⟩ := exists_height_pivot A (Finset.card_pos.mp <| by omega)
  have h₂ := sum_height_ge_card_sq_log_two A hcard hpos
  refine ⟨r, hr, ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- The maximum guaranteed lower bound for a natural-valued statistic is
attained by at least one of the sets of that size. -/
theorem exists_stat_witness {G : Finset ℕ → ℕ} {n k : ℕ}
    (hk : IsGreatest {m | ∀ A : Finset ℕ, A.card = n → m ≤ G A} k) :
    ∃ A : Finset ℕ, A.card = n ∧ G A = k := by
  by_contra h
  have hs : k+1 ∈ {m | ∀ A : Finset ℕ, A.card = n → m ≤ G A} := by
    intro A hA
    have hle : k ≤ G A := hk.1 A hA
    have hne : G A ≠ k := fun h' => h ⟨A, hA, h'⟩
    omega
  exact Nat.not_succ_le_self k <| hk.2 hs

/-- Any polynomial upper bound on `n` in terms of `f n` forces growth faster
than logarithmic.  Stated with a `1+f n` term to allow for endpoints. -/
theorem tendsto_div_log_of_polybound (f : ℕ → ℕ) {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ C * (1 + (f n : ℝ))^d) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  let B : ℝ := max 1 b
  have hz : Tendsto (fun n : ℕ => Real.log n ^ d / (n : ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 d one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hz' := (hz.const_mul (C * (1 + B)^d))
  simp only [mul_zero] at hz'
  have hlog := ((Real.tendsto_log_atTop).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [h, hz'.eventually_lt_const zero_lt_one, hlog,
    eventually_gt_atTop (0:ℕ)] with n hn hn' hln hn0
  change 1 ≤ Real.log n at hln
  have hlogpos : 0 < Real.log n := zero_lt_one.trans_le hln
  have hnreal : (0:ℝ) < n := by exact_mod_cast hn0
  have hasym : C * ((1 + B) * Real.log n)^d < n := by
    simp only [mul_pow, ← mul_assoc]
    rw [← div_lt_one hnreal]
    simpa only [mul_div_assoc] using hn'
  by_contra! hbad
  have : (f n : ℝ) < B * Real.log n :=
    ((div_lt_iff₀ hlogpos).mp hbad).trans_le
      (mul_le_mul_of_nonneg_right (le_max_right 1 b) hlogpos.le)
  have hscale : 1 + (f n : ℝ) ≤ (1+B)*Real.log n := by nlinarith
  have hc := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hscale d) hC
  linarith

end Erdos126
