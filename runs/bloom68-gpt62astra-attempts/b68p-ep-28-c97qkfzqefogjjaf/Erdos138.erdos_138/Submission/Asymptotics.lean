import Submission.Criteria

/-!
# Eventual cost bounds for the three tables

We estimate the logarithms before applying the exponential penalties. The label
cost has logarithm `O(n³ (1 + log n))`; the two extra word costs have logarithms
`O(n⁹)`. Only protection needs a comparison of coefficients at degree ten.
-/

set_option autoImplicit false

namespace E138

open Filter

private noncomputable abbrev L (a : ℕ) : ℝ := Real.log (a : ℝ)

private lemma L_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : L (a*b) = L a + L b := by
  simp only [L, Nat.cast_mul]
  exact Real.log_mul (by positivity) (by positivity)

private lemma L_pow (a j : ℕ) : L (a^j) = (j : ℝ) * L a := by
  simp only [L, Nat.cast_pow, Real.log_pow]

private lemma L_num {a : ℕ} (ha : 0 < a) : L a ≤ (a : ℝ) - 1 :=
  Real.log_le_sub_one_of_pos (by positivity)

private lemma L_two : L 2 ≤ 1 := by
  have h := L_num (by decide : 0 < 2)
  norm_num at h
  exact h

private lemma L_add_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    L (a+b) ≤ 1 + L a + L b := by
  have h : a+b ≤ 2*(a*b) := by
    have := Nat.le_mul_of_pos_right a hb
    have := Nat.le_mul_of_pos_left b ha
    omega
  calc
    L (a+b) ≤ L (2*(a*b)) := Real.log_le_log (by positivity) (by exact_mod_cast h)
    _ = L 2 + (L a + L b) := by rw [L_mul (by decide) (by positivity), L_mul ha hb]
    _ ≤ _ := by linarith only [L_two]

private abbrev labels (n : ℕ) := labelBound (n^10) (n^3) (4*(n^10)^2+2)

private lemma labels_pos (n : ℕ) : 0 < labels n := by unfold labels labelBound; positivity

/-- The factor four leaves room for a prefactor two and a half-unit cost bound. -/
private lemma labels_log {n : ℕ} (hn : 1 ≤ n) :
    L 4 + L (labels n) ≤ (53 + 240 * L n) * (n : ℝ)^3 := by
  have hpos : 0 < n := hn
  have h4 : L 4 ≤ 3 := by
    have h := L_num (by decide : 0 < 4)
    norm_num at h
    exact h
  have hb : L (4*(n^10)^2+2) ≤ 5 + 20 * L n := calc
    _ ≤ 1 + L (4*(n^10)^2) + L 2 := L_add_le (by positivity) (by decide)
    _ ≤ _ := by
      rw [L_mul (by decide) (by positivity), L_pow, L_pow]
      push_cast
      linarith only [h4, L_two]
  have hk : L (n^10+2) ≤ 2 + 10 * L n := calc
    _ ≤ 1 + L (n^10) + L 2 := L_add_le (by positivity) (by decide)
    _ ≤ _ := by rw [L_pow]; push_cast; linarith only [L_two]
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx3 : 1 ≤ (n : ℝ)^3 := one_le_pow₀ hx
  unfold labels labelBound
  rw [L_mul (by positivity) (by positivity)]
  simp only [L_pow, Nat.cast_ofNat, Nat.cast_pow]
  calc
    _ ≤ 3 + (2*((n : ℝ)^3*(5 + 20*L n)) + (n : ℝ)^3*(20*(2 + 10*L n))) := by gcongr
    _ ≤ _ := by linarith only [hx3]

private lemma eventually_const_lt_linear (C c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, C < c * (n : ℝ) :=
  (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop).eventually_gt_atTop C

private lemma eventually_labels (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, L 4 + L (labels n) < c * (n : ℝ)^4 := by
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).def
    (show 0 < c/480 by positivity)
  filter_upwards [eventually_ge_atTop 1, eventually_const_lt_linear 53 (c/2) (by positivity),
    hlog] with n hn hconst hsmall
  change ‖L n‖ ≤ c/480 * ‖(n : ℝ)‖ at hsmall
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at hsmall
  have he : 53 + 240*L n < c*n := by linarith only [(le_abs_self (L n)).trans hsmall, hconst]
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  calc
    _ ≤ _ := labels_log hn
    _ < (c*n)*(n : ℝ)^3 := mul_lt_mul_of_pos_right he (by positivity)
    _ = _ := by ring

private lemma dyadic_log_le (a n d : ℕ) : L (2^(a*n^d)) ≤ (a : ℝ)*(n : ℝ)^d := by
  rw [L_pow, Nat.cast_mul, Nat.cast_pow]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left L_two
    (show 0 ≤ (a : ℝ)*(n : ℝ)^d by positivity)

private lemma med_base_log (D : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    L (2^(D*n^5)+2) ≤ ((D : ℝ)+2)*(n : ℝ)^5 := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx5 : 1 ≤ (n : ℝ)^5 := one_le_pow₀ hx
  calc
    _ ≤ 1 + L (2^(D*n^5)) + L 2 := L_add_le (by positivity) (by decide)
    _ ≤ _ := by linarith only [hx5, dyadic_log_le D n 5, L_two]

private lemma big_base_log (A : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    L (2*coefBound (n^10) (n^3) (2^(A*n^7))+10) ≤ (11+8*(17+(A : ℝ)))*(n : ℝ)^7 := by
  let T : ℕ := 2^(A*n^7)
  have hpos : 0 < n := hn
  have hT : 0 < T := by dsimp [T]; positivity
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx7 : 1 ≤ (n : ℝ)^7 := one_le_pow₀ hx
  have hlog : L n ≤ (n : ℝ)^7 := calc
    L n ≤ (n : ℝ) := Real.log_le_self (by positivity)
    _ ≤ _ := by simpa using pow_le_pow_right₀ hx (by decide : 1 ≤ 7)
  have hsum : L (n^10+n^3+T+2) ≤ (17+(A : ℝ))*(n : ℝ)^7 := by
    have h₁ := L_add_le (show 0 < n^10 by positivity) (show 0 < n^3 by positivity)
    simp only [L_pow, Nat.cast_ofNat] at h₁
    have h₂ := L_add_le (show 0 < n^10+n^3 by positivity) hT
    have h₃ := L_add_le (show 0 < n^10+n^3+T by positivity) (by decide : 0 < 2)
    have ht : L T ≤ (A : ℝ)*(n : ℝ)^7 := dyadic_log_le A n 7
    linarith only [h₁, h₂, h₃, ht, hx7, hlog, L_two]
  have hcoef : 0 < coefBound (n^10) (n^3) T := by unfold coefBound; positivity
  have hten := L_num (by decide : 0 < 10)
  norm_num at hten
  calc
    _ ≤ 1 + L (2*coefBound (n^10) (n^3) T) + L 10 := L_add_le (by positivity) (by decide)
    _ ≤ _ := by
      rw [L_mul (by decide) hcoef, coefBound, L_pow, Nat.cast_ofNat]
      linarith only [L_two, hten, hsum, hx7]

/-- A word base with logarithm of degree `i` is raised to `6*n^j`.
In both cases `j+i=9`, so any positive degree-ten rate absorbs the result. -/
private lemma eventually_words (W : ℕ → ℕ) (j i : ℕ) (hdeg : j+i = 9) (C c : ℝ)
    (hc : 0 < c) (hW : ∀ n, 0 < W n) (hbase : ∀ n, 1 ≤ n → L (W n) ≤ C*(n : ℝ)^i) :
    ∀ᶠ n : ℕ in atTop, L 4 + L (labels n*((W n)^6)^(n^j)) < c*(n : ℝ)^10 := by
  filter_upwards [eventually_ge_atTop 1, eventually_labels 1 zero_lt_one,
    eventually_const_lt_linear (1+6*C) c hc] with n hn hY hC
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hxpos : (0 : ℝ) < n := zero_lt_one.trans_le hx
  have hY' : L 4 + L (labels n) ≤ (n : ℝ)^4 := by simpa using hY.le
  have hfour := pow_le_pow_right₀ hx (by decide : 4 ≤ 9)
  have hWn := hW n
  rw [L_mul (labels_pos n) (by positivity), L_pow, L_pow, Nat.cast_pow, Nat.cast_ofNat, ← add_assoc]
  calc
    _ ≤ (n : ℝ)^4 + (n : ℝ)^j*(6*(C*(n : ℝ)^i)) := by gcongr; exact hbase n hn
    _ = (n : ℝ)^4 + (6*C)*(n : ℝ)^9 := by rw [← hdeg, pow_add]; ring
    _ ≤ (1+6*C)*(n : ℝ)^9 := by linarith only [hfour]
    _ < (c*n)*(n : ℝ)^9 := mul_lt_mul_of_pos_right hC (by positivity)
    _ = _ := by ring

private lemma progression_log (A n : ℕ) :
    L (((2^(A*n^7))^(n^3))^2) = 2*(A : ℝ)*(n : ℝ)^10*L 2 := by
  simp only [L_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]
  ring

private noncomputable abbrev tableQ (A : ℕ) : ℝ := 10000*((A : ℝ)+1)

private lemma protection_log {A n : ℕ} (hA : 0 < A) (hn : 1 ≤ n) :
    L 2 + L (((2^(A*n^7))^(n^3))^2) < (tableQ A/2000-1)*(n : ℝ)^10 := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx10 : 1 ≤ (n : ℝ)^10 := one_le_pow₀ hx
  have hpos : (0 : ℝ) < n := zero_lt_one.trans_le hx
  have hfac : 0 < 2*(A : ℝ)*(n : ℝ)^10 := by positivity
  rw [progression_log, tableQ]
  linarith only [L_two, mul_le_mul_of_nonneg_left L_two hfac.le, hfac, hx10]

/-- A single log estimate controls both prefactors (two for creation, one for protection). -/
private lemma half_cost {B m : ℕ} {s : ℝ} (hB : 0 < B) (hm : 0 < m)
    (h : L (2*m) + L B < s) : (m : ℝ)*B*Real.exp (-s) < 1/2 := by
  have he := Real.exp_lt_exp.mpr (sub_neg.mpr h)
  simp only [L, sub_eq_add_neg, Real.exp_add, Real.exp_zero,
    Real.exp_log (show (0 : ℝ) < (2*m : ℕ) by positivity),
    Real.exp_log (show (0 : ℝ) < B by positivity)] at he
  push_cast at he
  linarith only [he]

/-- All three creation bounds, and both full-progression protection bounds,
hold simultaneously for the indicated scales. -/
theorem eventual_budget (A D : ℕ) (hA : 0 < A) : ∀ᶠ n : ℕ in Filter.atTop,
    let k := n^10; let r := n^3; let T := 2^(A*n^7); let b := 4*k^2+2
    let V := 2^(D*n^5); let YB := labelBound k r b
    Budget k (n^6) YB (YB*((V+2)^6)^(n^4)) (YB*((2*coefBound k r T+10)^6)^(n^2))
      ((T^r)^2) (10000*((A : ℝ)+1)) := by
  let q := tableQ A
  let M (n : ℕ) : ℕ := 2^(D*n^5)+2
  let B (n : ℕ) : ℕ := 2*coefBound (n^10) (n^3) (2^(A*n^7))+10
  have hM (n : ℕ) : 0 < M n := by dsimp [M]; positivity
  have hB (n : ℕ) : 0 < B n := by dsimp [B]; positivity
  have hm := eventually_words M 4 5 (by decide) ((D : ℝ)+2) (Real.exp (-q)/32)
    (by positivity) hM (fun _ hn => med_base_log D hn)
  have hb := eventually_words B 2 7 (by decide) (11+8*(17+(A : ℝ))) (Real.exp (-(lastRate q))/32)
    (by positivity) hB (fun _ hn => big_base_log A hn)
  filter_upwards [eventually_ge_atTop 1, eventually_labels (Real.exp (-1)/16) (by positivity),
    hm, hb] with n hn hs hm hb
  let ab : ℕ := ((2^(A*n^7))^(n^3))^2
  change Budget (n^10) (n^6) (labels n) (labels n*((M n)^6)^(n^4))
    (labels n*((B n)^6)^(n^2)) ab q
  have hY := labels_pos n
  have hmc := half_cost (show 0 < labels n*((M n)^6)^(n^4) by have := hM n; positivity)
    (m := 2) (by decide) hm
  have hbc := half_cost (show 0 < labels n*((B n)^6)^(n^2) by have := hB n; positivity)
    (m := 2) (by decide) hb
  have hsc := half_cost hY (m := 2) (by decide) hs
  have hac := half_cost (show 0 < ab by dsimp [ab]; positivity) (m := 1) (by decide)
    (protection_log hA hn)
  simp only [Nat.cast_ofNat] at hsc hmc hbc
  simp only [Nat.cast_one, one_mul] at hac
  have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hk : ((n^10 : ℕ) : ℝ) = (n : ℝ)^10 := by push_cast; rfl
  have hl : ((n^6 : ℕ) : ℝ) = (n : ℝ)^6 := by push_cast; rfl
  have es : -(Real.exp (-1))*((n : ℝ)^10/4)/(4*(n : ℝ)^6) =
      -(Real.exp (-1)/16*(n : ℝ)^4) := by field_simp; ring
  have ec (z x : ℝ) : -(Real.exp (-z))*(x/4)/(4*2) = -(Real.exp (-z)/32*x) := by ring
  have ep (x : ℝ) : x-q*(x/1000)/2 = -((q/2000-1)*x) := by ring
  have ep' (x : ℝ) : x-lastRate q*(Real.exp (-q)*x/1000)/2 = x-q*(x/1000)/2 := by
    unfold lastRate
    field_simp
  constructor
  · rw [hk, hl, es]
    exact hsc.trans (by norm_num)
  · rw [hk, ec, ep]
    exact (add_lt_add hmc hac).trans_le (by norm_num)
  · rw [hk, ec, ep', ep]
    exact (add_lt_add hbc hac).trans_le (by norm_num)

end E138
