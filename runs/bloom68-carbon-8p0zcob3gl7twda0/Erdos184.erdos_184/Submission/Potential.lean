/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.GraphDecomp

/-!
# Superadditive Potential Function and Sublinear Expander Splitting (Operation A)

This module defines the superadditive vertex potential
  `f(0) = 0`, `f(m) = m * (2 - 1 / ln(20 * m))` for `m ≥ 1`,
and the sublinear expansion rate
  `ε(x) = 1 / (16 * (ln(40 * x))^2)` for `x ≥ 1`.

Using only elementary algebra and `Real.log_le_sub_one_of_pos` (zero derivative calculus), we prove:
1. Linear bounds `(3 / 2) * m ≤ f(m) < 2 * m` for `m ≥ 1`, hence `f =O[atTop] id`.
2. Strict unit-step growth `f(m) - f(m - r) ≥ (3 / 2) * r` for `r ≤ m`.
3. Superadditivity with overlap (Operation A): for `1 ≤ x ≤ m / 2` and `b ≤ (1 / 2) * ε(x) * x`,
   `x + b < m` and `f(x + b) + f(m - x) ≤ f(m) - ε(x) * x`.
4. Exact edge-partition splitting when a graph fails `s₀`-robust `ε`-sublinear expansion.
-/

open Filter SimpleGraph

namespace Erdos184Proof

/-- Robustness parameter `s₀ = 1000` for sublinear expansion. -/
def robustnessS0 : ℕ := 1000

/-- Auxiliary multiplier `g(m) = 2 - 1 / ln(20 * m)` for `m ≥ 1` (`0` at `0`). -/
noncomputable def potentialG (m : ℕ) : ℝ :=
  if m = 0 then 0 else 2 - 1 / Real.log (20 * (m : ℝ))

/-- Superadditive potential `f(m) = m * g(m)`. -/
noncomputable def potentialF (m : ℕ) : ℝ :=
  (m : ℝ) * potentialG m

/-- Sublinear expansion rate `ε(x) = 1 / (16 * (ln(40 * x))^2)` for `x ≥ 1`. -/
noncomputable def epsSublinear (x : ℕ) : ℝ :=
  if x = 0 then 0 else 1 / (16 * (Real.log (40 * (x : ℝ))) ^ 2)

@[simp]
lemma potentialF_zero : potentialF 0 = 0 := by
  simp [potentialF, potentialG]

/-- Elementary bound `2 < ln(20)` via `exp(1) < 3`. -/
lemma two_lt_log_twenty : (2 : ℝ) < Real.log 20 := by
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp2 : Real.exp 2 < 20 := by
    have h11 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hlt := Real.log_lt_log (Real.exp_pos 2) hexp2
  rwa [Real.log_exp] at hlt

lemma two_lt_log_twenty_mul {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) < Real.log (20 * (m : ℝ)) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hle : (20 : ℝ) ≤ 20 * (m : ℝ) := by linarith
  exact lt_of_lt_of_le two_lt_log_twenty (Real.log_le_log (by norm_num) hle)

lemma two_lt_log_forty_mul {x : ℕ} (hx : 1 ≤ x) :
    (2 : ℝ) < Real.log (40 * (x : ℝ)) := by
  have hx_real : (1 : ℝ) ≤ (x : ℝ) := Nat.one_le_cast.mpr hx
  have hle : (20 : ℝ) ≤ 40 * (x : ℝ) := by linarith
  exact lt_of_lt_of_le two_lt_log_twenty (Real.log_le_log (by norm_num) hle)

lemma potentialG_bounds {m : ℕ} (hm : 1 ≤ m) :
    (3 / 2 : ℝ) < potentialG m ∧ potentialG m < 2 := by
  have hm0 : m ≠ 0 := by omega
  have hlog : (2 : ℝ) < Real.log (20 * (m : ℝ)) := two_lt_log_twenty_mul hm
  have hlog_pos : 0 < Real.log (20 * (m : ℝ)) := by linarith
  simp only [potentialG, hm0, ↓reduceIte]
  constructor
  · have hdiv : 1 / Real.log (20 * (m : ℝ)) < 1 / 2 :=
      one_div_lt_one_div_of_lt (by norm_num) hlog
    linarith
  · have hdiv_pos : 0 < 1 / Real.log (20 * (m : ℝ)) := one_div_pos.mpr hlog_pos
    linarith

lemma potentialG_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    potentialG a ≤ potentialG b := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have ha_log : 0 < Real.log (20 * (a : ℝ)) := by
    linarith [two_lt_log_twenty_mul ha]
  have hab_real : (20 : ℝ) * (a : ℝ) ≤ 20 * (b : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  have ha_pos : (0 : ℝ) < 20 * (a : ℝ) := by
    have : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
    linarith
  have hlog_le : Real.log (20 * (a : ℝ)) ≤ Real.log (20 * (b : ℝ)) :=
    Real.log_le_log ha_pos hab_real
  simp only [potentialG, ha0, hb0, ↓reduceIte]
  have hdiv : 1 / Real.log (20 * (b : ℝ)) ≤ 1 / Real.log (20 * (a : ℝ)) :=
    one_div_le_one_div_of_le ha_log hlog_le
  linarith

lemma potentialF_bounds {m : ℕ} (hm : 1 ≤ m) :
    (3 / 2 : ℝ) * (m : ℝ) ≤ potentialF m ∧ potentialF m < 2 * (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨hlo, hhi⟩ := potentialG_bounds hm
  unfold potentialF
  exact ⟨by nlinarith, by nlinarith⟩

lemma potentialF_nonneg (m : ℕ) : 0 ≤ potentialF m := by
  by_cases hm : m = 0
  · simp [hm]
  · have h1 : 1 ≤ m := by omega
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith [(potentialF_bounds h1).1]

lemma potentialF_le_two_mul (m : ℕ) : potentialF m ≤ 2 * (m : ℝ) := by
  by_cases hm : m = 0
  · simp [hm]
  · exact le_of_lt (potentialF_bounds (by omega)).2

lemma potentialF_isBigO : potentialF =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (potentialF_nonneg n), Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact potentialF_le_two_mul n

/-- Unit step lower bound `f(m) - f(m - 1) ≥ 3 / 2` for `m ≥ 1`. -/
lemma potentialF_succ_sub (m : ℕ) :
    (3 / 2 : ℝ) ≤ potentialF (m + 1) - potentialF m := by
  by_cases hm : m = 0
  · subst hm
    simp only [Nat.zero_add, potentialF_zero, sub_zero]
    simpa using (potentialF_bounds (le_refl 1)).1
  · have hm1 : 1 ≤ m := by omega
    have hg_mono : potentialG m ≤ potentialG (m + 1) :=
      potentialG_mono hm1 (Nat.le_succ m)
    have hg_lo : (3 / 2 : ℝ) < potentialG (m + 1) :=
      (potentialG_bounds (by omega)).1
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    unfold potentialF
    push_cast
    nlinarith

/-- Multi-step lower bound `f(m) - f(m - r) ≥ (3 / 2) * r` for `r ≤ m`. -/
lemma potentialF_sub_ge {m r : ℕ} (hr : r ≤ m) :
    (3 / 2 : ℝ) * (r : ℝ) ≤ potentialF m - potentialF (m - r) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ m := by omega
    have hstep := potentialF_succ_sub (m - k - 1)
    have heq : m - k - 1 + 1 = m - k := by omega
    rw [heq] at hstep
    have heq2 : m - (k + 1) = m - k - 1 := by omega
    rw [heq2]
    have hih := ih hk
    push_cast
    linarith

lemma potentialF_mono {a b : ℕ} (hab : a ≤ b) : potentialF a ≤ potentialF b := by
  have h := potentialF_sub_ge (m := b) (r := b - a) (Nat.sub_le b a)
  have heq : b - (b - a) = a := Nat.sub_sub_self hab
  rw [heq] at h
  have hnonneg : (0 : ℝ) ≤ (3 / 2 : ℝ) * ((b - a : ℕ) : ℝ) := by positivity
  linarith

lemma epsSublinear_pos {x : ℕ} (hx : 1 ≤ x) : 0 < epsSublinear x := by
  have hx0 : x ≠ 0 := by omega
  have hlog : 0 < Real.log (40 * (x : ℝ)) := by linarith [two_lt_log_forty_mul hx]
  simp only [epsSublinear, hx0, ↓reduceIte]
  positivity

lemma epsSublinear_le_inv_sixty_four (x : ℕ) : epsSublinear x ≤ 1 / 64 := by
  by_cases hx : x = 0
  · simp [epsSublinear, hx]
  · have hx1 : 1 ≤ x := by omega
    have hlog : (2 : ℝ) < Real.log (40 * (x : ℝ)) := two_lt_log_forty_mul hx1
    have hsq : (64 : ℝ) ≤ 16 * (Real.log (40 * (x : ℝ))) ^ 2 := by nlinarith
    simp only [epsSublinear, hx, ↓reduceIte]
    exact one_div_le_one_div_of_le (by norm_num) hsq

/-- Uniform positive lower bound `x * ε(x) ≥ 1 / 6000` for every `x ≥ 1`, proved via two
applications of `Real.sqrt` and `Real.log_le_sub_one_of_pos`. -/
lemma mul_epsSublinear_ge {x : ℕ} (hx : 1 ≤ x) :
    (1 / 6000 : ℝ) ≤ epsSublinear x * (x : ℝ) := by
  have hx0 : x ≠ 0 := by omega
  have hx_real : (1 : ℝ) ≤ (x : ℝ) := Nat.one_le_cast.mpr hx
  have h40_pos : (0 : ℝ) < 40 * (x : ℝ) := by linarith
  by_cases hsmall : x ≤ 10240
  · -- For `x ≤ 10240`, `40 * x ≤ 409600 < 2^19 < exp(19)`, so `ln(40 x) < 19`.
    have hexp1_gt_two : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (x := 1) one_ne_zero
      linarith
    have hexp19 : (409600 : ℝ) < Real.exp 19 := by
      have hpow : (2 : ℝ) ^ 19 < (Real.exp 1) ^ 19 :=
        pow_lt_pow_left₀ hexp1_gt_two (by norm_num) (by norm_num)
      have hexp_pow : (Real.exp 1) ^ 19 = Real.exp 19 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h219 : (409600 : ℝ) < (2 : ℝ) ^ 19 := by norm_num
      linarith
    have hx_le : (40 : ℝ) * (x : ℝ) ≤ 409600 := by
      have : (x : ℝ) ≤ 10240 := Nat.cast_le.mpr hsmall
      linarith
    have hlog19 : Real.log (40 * (x : ℝ)) < 19 := by
      have hlt := Real.log_lt_log h40_pos (lt_of_le_of_lt hx_le hexp19)
      rwa [Real.log_exp] at hlt
    have hlog_pos : 0 < Real.log (40 * (x : ℝ)) := by linarith [two_lt_log_forty_mul hx]
    have hdenom : 16 * (Real.log (40 * (x : ℝ))) ^ 2 ≤ 6000 := by nlinarith
    simp only [epsSublinear, hx0, ↓reduceIte]
    calc
      (1 / 6000 : ℝ) ≤ 1 / (16 * (Real.log (40 * (x : ℝ))) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hdenom
      _ ≤ 1 / (16 * (Real.log (40 * (x : ℝ))) ^ 2) * (x : ℝ) :=
        le_mul_of_one_le_right (by positivity) hx_real
  · -- For `x > 10240`, `u = √(√(40 x))` gives `ln(40 x) = 4 ln u ≤ 4 u`, so `(ln(40 x))^2 ≤ x`.
    push Not at hsmall
    let s1 := Real.sqrt (40 * (x : ℝ))
    let u := Real.sqrt s1
    have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr h40_pos
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hs1_pos
    have hu2 : u ^ 2 = s1 := Real.sq_sqrt (le_of_lt hs1_pos)
    have hs12 : s1 ^ 2 = 40 * (x : ℝ) := Real.sq_sqrt (le_of_lt h40_pos)
    have hu4 : u ^ 4 = 40 * (x : ℝ) := by
      calc
        u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = s1 ^ 2 := by rw [hu2]
        _ = 40 * (x : ℝ) := hs12
    have hlog_u : Real.log (40 * (x : ℝ)) ≤ 4 * u := by
      rw [← hu4, Real.log_pow]
      have hle := Real.log_le_sub_one_of_pos hu_pos
      push_cast
      linarith
    have hlog_pos : 0 < Real.log (40 * (x : ℝ)) := by linarith [two_lt_log_forty_mul hx]
    have hlog_sq : (Real.log (40 * (x : ℝ))) ^ 2 ≤ 16 * s1 := by
      calc
        (Real.log (40 * (x : ℝ))) ^ 2 ≤ (4 * u) ^ 2 := by nlinarith
        _ = 16 * u ^ 2 := by ring
        _ = 16 * s1 := by rw [hu2]
    have hx_gt : (10240 : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_of_lt hsmall
    have hs1_le : 16 * s1 ≤ (x : ℝ) := by
      have hsq : (16 * s1) ^ 2 ≤ (x : ℝ) ^ 2 := by
        calc
          (16 * s1) ^ 2 = 256 * s1 ^ 2 := by ring
          _ = 10240 * (x : ℝ) := by rw [hs12]; ring
          _ ≤ (x : ℝ) ^ 2 := by nlinarith
      nlinarith [hs1_pos]
    have hdenom : 16 * (Real.log (40 * (x : ℝ))) ^ 2 ≤ 16 * (x : ℝ) := by linarith
    simp only [epsSublinear, hx0, ↓reduceIte]
    have h16 : (1 / 16 : ℝ) ≤ 1 / (16 * (Real.log (40 * (x : ℝ))) ^ 2) * (x : ℝ) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      linarith
    linarith

/-- **Superadditivity with Overlap (Operation A Inequality)**:
For `1 ≤ x ≤ m / 2` and `b ≤ (1 / 2) * ε(x) * x`, we have `x + b < m` and
`f(x + b) + f(m - x) ≤ f(m) - ε(x) * x`. -/
theorem potentialF_split_overlap {m x b : ℕ}
    (hx1 : 1 ≤ x) (hxm : 2 * x ≤ m)
    (hb : (b : ℝ) ≤ (1 / 2 : ℝ) * epsSublinear x * (x : ℝ)) :
    x + b < m ∧
      potentialF (x + b) + potentialF (m - x) ≤ potentialF m - epsSublinear x * (x : ℝ) := by
  have hx_real : (1 : ℝ) ≤ (x : ℝ) := Nat.one_le_cast.mpr hx1
  have hxm_real : 2 * (x : ℝ) ≤ (m : ℝ) := by exact_mod_cast hxm
  have heps_le : epsSublinear x ≤ 1 / 64 := epsSublinear_le_inv_sixty_four x
  have hb_lt_half : (b : ℝ) ≤ (1 / 128 : ℝ) * (x : ℝ) := by nlinarith
  have hxb_le : ((x + b : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ) := by
    push_cast
    linarith
  have hxb_lt_m : x + b < m := by
    have : ((x + b : ℕ) : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨hxb_lt_m, ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hmx1 : 1 ≤ m - x := by omega
  have hxb1 : 1 ≤ x + b := by omega
  -- Lower bound `g(m) - g(x + b) ≥ 2 * ε(x)` by splitting on `ln(20 m) ⋚ 2 ln(20(x + b))`.
  let Lm := Real.log (20 * (m : ℝ))
  let Lxb := Real.log (20 * ((x + b : ℕ) : ℝ))
  let L40 := Real.log (40 * (x : ℝ))
  have hLm_gt : 2 < Lm := two_lt_log_twenty_mul hm1
  have hLxb_gt : 2 < Lxb := two_lt_log_twenty_mul hxb1
  have hL40_gt : 2 < L40 := two_lt_log_forty_mul hx1
  have hLxb_le_L40 : Lxb ≤ L40 := by
    apply Real.log_le_log
    · have : (1 : ℝ) ≤ ((x + b : ℕ) : ℝ) := Nat.one_le_cast.mpr hxb1
      linarith
    · push_cast
      linarith
  have hg_diff : 2 * epsSublinear x ≤ potentialG m - potentialG (x + b) := by
    have hm0 : m ≠ 0 := by omega
    have hxb0 : x + b ≠ 0 := by omega
    have hx0 : x ≠ 0 := by omega
    simp only [potentialG, hm0, hxb0, ↓reduceIte, epsSublinear, hx0]
    change 2 * (1 / (16 * L40 ^ 2)) ≤ (2 - 1 / Lm) - (2 - 1 / Lxb)
    have hsub : (2 - 1 / Lm) - (2 - 1 / Lxb) = (Lm - Lxb) / (Lxb * Lm) := by
      field_simp [show Lm ≠ 0 by linarith, show Lxb ≠ 0 by linarith]
      ring
    rw [hsub]
    by_cases hcase : 2 * Lxb ≤ Lm
    · -- Case 1: `Lm ≥ 2 * Lxb`, so `(Lm - Lxb)/(Lxb * Lm) ≥ 1 / (2 * Lxb) ≥ 1 / (8 * L40^2)`.
      have h1 : Lxb * Lm ≤ 2 * (Lxb * Lm) := by nlinarith
      have hnum : (1 / 2 : ℝ) * Lm ≤ Lm - Lxb := by linarith
      have hstep1 : 1 / (2 * Lxb) ≤ (Lm - Lxb) / (Lxb * Lm) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hstep2 : 2 * (1 / (16 * L40 ^ 2)) ≤ 1 / (2 * Lxb) := by
        rw [show 2 * (1 / (16 * L40 ^ 2)) = 1 / (8 * L40 ^ 2) by ring]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      exact le_trans hstep2 hstep1
    · -- Case 2: `Lm < 2 * Lxb`, and `Lm - Lxb = -ln((x+b)/m) ≥ 1 - (x+b)/m ≥ 1/4`.
      push Not at hcase
      have hpos_m : (0 : ℝ) < 20 * (m : ℝ) := by positivity
      have hpos_xb : (0 : ℝ) < 20 * ((x + b : ℕ) : ℝ) := by positivity
      have hlog_gap : (1 / 4 : ℝ) ≤ Lm - Lxb := by
        have hquot_pos : 0 < (20 * ((x + b : ℕ) : ℝ)) / (20 * (m : ℝ)) := by positivity
        have hle := Real.log_le_sub_one_of_pos hquot_pos
        rw [Real.log_div (ne_of_gt hpos_xb) (ne_of_gt hpos_m)] at hle
        have hsimp : (20 * ((x + b : ℕ) : ℝ)) / (20 * (m : ℝ)) =
            ((x + b : ℕ) : ℝ) / (m : ℝ) := by
          field_simp
        rw [hsimp] at hle
        have hfrac : ((x + b : ℕ) : ℝ) / (m : ℝ) ≤ 3 / 4 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        change (1 / 4 : ℝ) ≤ Real.log (20 * (m : ℝ)) - Real.log (20 * ((x + b : ℕ) : ℝ))
        linarith
      have hdenom_le : Lxb * Lm ≤ 2 * L40 ^ 2 := by nlinarith
      rw [show 2 * (1 / (16 * L40 ^ 2)) = 1 / (8 * L40 ^ 2) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  -- Assemble `f(m) - f(x + b) - f(m - x) ≥ x * (g(m) - g(x + b)) - 2 * b ≥ ε(x) * x`.
  have hg_mx : potentialG (m - x) ≤ potentialG m := potentialG_mono hmx1 (Nat.sub_le m x)
  have hg_xb_lt : potentialG (x + b) < 2 := (potentialG_bounds hxb1).2
  have hmx_cast : ((m - x : ℕ) : ℝ) = (m : ℝ) - (x : ℝ) := Nat.cast_sub (by omega)
  have hxb_cast : ((x + b : ℕ) : ℝ) = (x : ℝ) + (b : ℝ) := Nat.cast_add x b
  have hmx_nonneg : (0 : ℝ) ≤ (m : ℝ) - (x : ℝ) := by linarith
  have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  unfold potentialF
  rw [hmx_cast, hxb_cast]
  nlinarith

/-- Disconnected / pure superadditivity: for all `a, b : ℕ`, `f(a) + f(b) ≤ f(a + b)`. -/
lemma potentialF_superadd (a b : ℕ) :
    potentialF a + potentialF b ≤ potentialF (a + b) := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · by_cases hab : a ≤ b
      · have ha1 : 1 ≤ a := by omega
        have heps : 0 < epsSublinear a := epsSublinear_pos ha1
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
        have h := (potentialF_split_overlap (m := a + b) (x := a) (b := 0)
          ha1 (by omega) (by simp; positivity)).2
        have hpos : 0 < epsSublinear a * (a : ℝ) := mul_pos heps ha_pos
        have heq : a + b - a = b := Nat.add_sub_cancel_left a b
        rw [Nat.add_zero, heq] at h
        linarith
      · have hb1 : 1 ≤ b := by omega
        have heps : 0 < epsSublinear b := epsSublinear_pos hb1
        have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
        have h := (potentialF_split_overlap (m := a + b) (x := b) (b := 0)
          hb1 (by omega) (by simp; positivity)).2
        have hpos : 0 < epsSublinear b * (b : ℝ) := mul_pos heps hb_pos
        have heq : a + b - b = a := Nat.add_sub_cancel a b
        rw [Nat.add_zero, heq] at h
        linarith

/-- Proper disconnected split gains at least `1 / 6000` in potential. -/
lemma potentialF_proper_split {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    potentialF a + potentialF b + (1 / 6000 : ℝ) ≤ potentialF (a + b) := by
  by_cases hab : a ≤ b
  · have heps : 0 < epsSublinear a := epsSublinear_pos ha
    have h := (potentialF_split_overlap (m := a + b) (x := a) (b := 0)
      ha (by omega) (by simp; positivity)).2
    have hmin := mul_epsSublinear_ge ha
    have heq : a + b - a = b := Nat.add_sub_cancel_left a b
    rw [Nat.add_zero, heq] at h
    linarith
  · have heps : 0 < epsSublinear b := epsSublinear_pos hb
    have h := (potentialF_split_overlap (m := a + b) (x := b) (b := 0)
      hb (by omega) (by simp; positivity)).2
    have hmin := mul_epsSublinear_ge hb
    have heq : a + b - b = a := Nat.add_sub_cancel a b
    rw [Nat.add_zero, heq] at h
    linarith

/-- Sum of `potentialF` over any `Finset` of natural numbers is bounded by `potentialF` of the sum. -/
lemma potentialF_sum_le {ι : Type*} (I : Finset ι) (w : ι → ℕ) :
    ∑ i ∈ I, potentialF (w i) ≤ potentialF (∑ i ∈ I, w i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (add_le_add_right ih _) (potentialF_superadd (w a) (∑ i ∈ s, w i))

/- Sublinear Expander Definition and Operation A Graph Split -/

open scoped Classical in
/-- External vertex neighborhood `N_G(X) \ X` of a vertex subset `X` in `G`. -/
noncomputable def extNeighborhood {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Finset V) : Finset V :=
  Finset.univ.filter (fun v ↦ v ∉ X ∧ ∃ u ∈ X, G.Adj u v)

open scoped Classical in
/-- `G` is an `s₀`-robust `ε`-sublinear expander if for every `X` with `1 ≤ |X| ≤ |V| / 2` and
every subgraph `F ≤ G` of at most `s₀ * ε(|X|) * |X|` edges, `|N_{G \ F}(X) \ X| > (1/2) ε(|X|) |X|`. -/
def IsRobustSublinearExpander {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (X : Finset V), 1 ≤ X.card → 2 * X.card ≤ Fintype.card V →
    ∀ (F : SimpleGraph V), F ≤ G →
      (F.edgeFinset.card : ℝ) ≤ (robustnessS0 : ℝ) * epsSublinear X.card * (X.card : ℝ) →
      (1 / 2 : ℝ) * epsSublinear X.card * (X.card : ℝ) <
        ((extNeighborhood (G \ F) X).card : ℝ)

open scoped Classical in
/-- **Operation A (Sparse-Cut Split)**:
If `G` on `m` vertices is NOT an `s₀`-robust `ε`-sublinear expander, `G` splits edge-disjointly
into `F` (single edges) and two smaller graphs `H₁` on `S₁`, `H₂` on `S₂` with
`|S₁| < m`, `|S₂| < m`, `|F| ≤ s₀ * (f(m) - f(|S₁|) - f(|S₂|))`, and `f(|S₁|) + f(|S₂|) < f(m)`. -/
theorem operationA_split {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hnot : ¬ IsRobustSublinearExpander G) :
    ∃ (F : SimpleGraph V) (S₁ S₂ : Finset V)
      (H₁ : SimpleGraph ↥S₁) (H₂ : SimpleGraph ↥S₂),
      let emb₁ : ↥S₁ ↪ V := Function.Embedding.subtype (· ∈ S₁)
      let emb₂ : ↥S₂ ↪ V := Function.Embedding.subtype (· ∈ S₂)
      S₁.card < Fintype.card V ∧
      S₂.card < Fintype.card V ∧
      H₁.edgeFinset.card ≤ G.edgeFinset.card ∧
      H₂.edgeFinset.card ≤ G.edgeFinset.card ∧
      Disjoint F (H₁.map emb₁) ∧
      Disjoint F (H₂.map emb₂) ∧
      Disjoint (H₁.map emb₁) (H₂.map emb₂) ∧
      F ⊔ H₁.map emb₁ ⊔ H₂.map emb₂ = G ∧
      potentialF S₁.card + potentialF S₂.card < potentialF (Fintype.card V) ∧
      (F.edgeFinset.card : ℝ) ≤
        (robustnessS0 : ℝ) *
          (potentialF (Fintype.card V) - potentialF S₁.card - potentialF S₂.card) := by
  unfold IsRobustSublinearExpander at hnot
  push Not at hnot
  obtain ⟨X, hx1, hxm, F, hFG, hF_card, hb_le⟩ := hnot
  let B := extNeighborhood (G \ F) X
  let S₁ := X ∪ B
  let S₂ := Finset.univ \ X
  have hdisj_XB : Disjoint X B := by
    rw [Finset.disjoint_left]
    intro v hvX hvB
    simp only [B, extNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and] at hvB
    exact hvB.1 hvX
  have hS₁_card : S₁.card = X.card + B.card := Finset.card_union_of_disjoint hdisj_XB
  have hS₂_card : S₂.card = Fintype.card V - X.card := by
    simp [S₂, Finset.card_sdiff]
  obtain ⟨hxb_lt, hpot_le⟩ := potentialF_split_overlap hx1 hxm hb_le
  -- Define `H₁` (edges of `G \ F` touching `X`) and `H₂` (edges of `G \ F` disjoint from `X`).
  let H₁ : SimpleGraph ↥S₁ :=
    { Adj := fun a b ↦ (G \ F).Adj a.1 b.1 ∧ (a.1 ∈ X ∨ b.1 ∈ X)
      symm := ⟨fun a b h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun a h ↦ (G \ F).loopless.irrefl a.1 h.1⟩ }
  let H₂ : SimpleGraph ↥S₂ :=
    { Adj := fun a b ↦ (G \ F).Adj a.1 b.1
      symm := ⟨fun a b hadj ↦ hadj.symm⟩
      loopless := ⟨fun a hadj ↦ (G \ F).loopless.irrefl a.1 hadj⟩ }
  let emb₁ : ↥S₁ ↪ V := Function.Embedding.subtype (· ∈ S₁)
  let emb₂ : ↥S₂ ↪ V := Function.Embedding.subtype (· ∈ S₂)
  have hmap₁_adj : ∀ u v : V, (H₁.map emb₁).Adj u v ↔ (G \ F).Adj u v ∧ (u ∈ X ∨ v ∈ X) := by
    intro u v
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, ⟨hadj, hor⟩, rfl, rfl⟩
      exact ⟨hadj, hor⟩
    · rintro ⟨hadj, hor⟩
      have huS₁ : u ∈ S₁ := by
        rcases hor with huX | hvX
        · exact Finset.mem_union_left B huX
        · by_cases huX : u ∈ X
          · exact Finset.mem_union_left B huX
          · apply Finset.mem_union_right X
            simp only [B, extNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨huX, v, hvX, hadj.symm⟩
      have hvS₁ : v ∈ S₁ := by
        rcases hor with huX | hvX
        · by_cases hvX : v ∈ X
          · exact Finset.mem_union_left B hvX
          · apply Finset.mem_union_right X
            simp only [B, extNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hvX, u, huX, hadj⟩
        · exact Finset.mem_union_left B hvX
      exact ⟨⟨u, huS₁⟩, ⟨v, hvS₁⟩, ⟨hadj, hor⟩, rfl, rfl⟩
  have hmap₂_adj : ∀ u v : V, (H₂.map emb₂).Adj u v ↔ (G \ F).Adj u v ∧ u ∉ X ∧ v ∉ X := by
    intro u v
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, hadj, rfl, rfl⟩
      have ha : a.1 ∉ X := (Finset.mem_sdiff.mp a.2).2
      have hb : b.1 ∉ X := (Finset.mem_sdiff.mp b.2).2
      exact ⟨hadj, ha, hb⟩
    · rintro ⟨hadj, hu, hv⟩
      have huS₂ : u ∈ S₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
      have hvS₂ : v ∈ S₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      exact ⟨⟨u, huS₂⟩, ⟨v, hvS₂⟩, hadj, rfl, rfl⟩
  have hH₁_edges : H₁.edgeFinset.card ≤ G.edgeFinset.card := by
    have hinj : Function.Injective emb₁.sym2Map := emb₁.sym2Map.injective
    have hsub : H₁.edgeFinset.image emb₁.sym2Map ⊆ G.edgeFinset := by
      intro e he
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
      induction e₀ with
      | h a b =>
        rw [mem_edgeFinset, mem_edgeSet] at he₀
        simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
        exact (sdiff_le : G \ F ≤ G) he₀.1
    calc
      H₁.edgeFinset.card = (H₁.edgeFinset.image emb₁.sym2Map).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
  have hH₂_edges : H₂.edgeFinset.card ≤ G.edgeFinset.card := by
    have hinj : Function.Injective emb₂.sym2Map := emb₂.sym2Map.injective
    have hsub : H₂.edgeFinset.image emb₂.sym2Map ⊆ G.edgeFinset := by
      intro e he
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
      induction e₀ with
      | h a b =>
        rw [mem_edgeFinset, mem_edgeSet] at he₀
        simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
        exact (sdiff_le : G \ F ≤ G) he₀
    calc
      H₂.edgeFinset.card = (H₂.edgeFinset.image emb₂.sym2Map).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
  refine ⟨F, S₁, S₂, H₁, H₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS₁_card]; exact hxb_lt
  · rw [hS₂_card]; omega
  · convert hH₁_edges
  · convert hH₂_edges
  · rw [disjoint_iff_inf_le]
    intro u v ⟨hF_uv, h1_uv⟩
    change (H₁.map emb₁).Adj u v at h1_uv
    rw [hmap₁_adj] at h1_uv
    exact h1_uv.1.2 hF_uv
  · rw [disjoint_iff_inf_le]
    intro u v ⟨hF_uv, h2_uv⟩
    change (H₂.map emb₂).Adj u v at h2_uv
    rw [hmap₂_adj] at h2_uv
    exact h2_uv.1.2 hF_uv
  · rw [disjoint_iff_inf_le]
    intro u v ⟨h1_uv, h2_uv⟩
    change (H₁.map emb₁).Adj u v at h1_uv
    change (H₂.map emb₂).Adj u v at h2_uv
    rw [hmap₁_adj] at h1_uv
    rw [hmap₂_adj] at h2_uv
    rcases h1_uv.2 with huX | hvX
    · exact h2_uv.2.1 huX
    · exact h2_uv.2.2 hvX
  · ext u v
    change (F ⊔ H₁.map emb₁ ⊔ H₂.map emb₂).Adj u v ↔ G.Adj u v
    simp only [sup_adj, hmap₁_adj, hmap₂_adj, sdiff_adj]
    constructor
    · rintro ((hF_uv | ⟨⟨hG, _⟩, _⟩) | ⟨⟨hG, _⟩, _⟩)
      · exact hFG hF_uv
      · exact hG
      · exact hG
    · intro hG
      by_cases hF_uv : F.Adj u v
      · exact Or.inl (Or.inl hF_uv)
      · by_cases hor : u ∈ X ∨ v ∈ X
        · exact Or.inl (Or.inr ⟨⟨hG, hF_uv⟩, hor⟩)
        · push Not at hor
          exact Or.inr ⟨⟨hG, hF_uv⟩, hor⟩
  · rw [hS₁_card, hS₂_card]
    have hpos : 0 < epsSublinear X.card * (X.card : ℝ) :=
      mul_pos (epsSublinear_pos hx1) (by exact_mod_cast (show 0 < X.card by omega))
    linarith
  · rw [hS₁_card, hS₂_card]
    have hdiff : epsSublinear X.card * (X.card : ℝ) ≤
        potentialF (Fintype.card V) - potentialF (X.card + B.card) -
          potentialF (Fintype.card V - X.card) := by linarith
    have hs0_nonneg : (0 : ℝ) ≤ (robustnessS0 : ℝ) := by positivity
    calc
      (F.edgeFinset.card : ℝ) ≤ (robustnessS0 : ℝ) * (epsSublinear X.card * (X.card : ℝ)) := by
        linarith
      _ ≤ (robustnessS0 : ℝ) *
          (potentialF (Fintype.card V) - potentialF (X.card + B.card) -
            potentialF (Fintype.card V - X.card)) :=
        mul_le_mul_of_nonneg_left hdiff hs0_nonneg

end Erdos184Proof
