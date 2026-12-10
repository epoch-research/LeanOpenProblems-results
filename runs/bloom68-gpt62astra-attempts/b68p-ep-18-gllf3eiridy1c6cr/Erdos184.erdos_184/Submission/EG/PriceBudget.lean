import Submission.EG.Basic

/-! # A bounded unit price for the cover induction

Taking the binary logarithm *after* raising the order to the fourth power
resolves a four-fifths shrink even within one binary scale. Thus the reciprocal
rank gives a monotone price with a quantitative gain at every sparse split.
-/

namespace EG.Price

private def rank (n : ℕ) : ℕ := (n^4).log2 + 2

/-- The fraction of the final linear price available at order `n`. -/
noncomputable def g (n : ℕ) : ℝ := 1 - 1 / (rank n : ℝ)

private theorem log2_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) h

private theorem rank_mono : Monotone rank := fun _ _ h =>
  Nat.add_le_add_right (log2_mono (Nat.pow_le_pow_left h 4)) 2

private theorem rank_pos (n : ℕ) : 0 < (rank n : ℝ) := by
  unfold rank
  positivity

private theorem rank_le (n : ℕ) : rank n ≤ 5 * lg n := by
  by_cases hn : n = 0
  · subst n; decide
  have hp : n^4 < 2^(4 * lg n) := calc
    _ < (2^(lg n))^4 := Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)
    _ = _ := by rw [← pow_mul, Nat.mul_comm (lg n) 4]
  have hl := (Nat.log2_lt (pow_ne_zero _ hn)).2 hp
  have hk : 1 ≤ lg n := Nat.succ_pos _
  unfold rank
  omega

private theorem rank_drop {m n : ℕ} (hn : 2 ≤ n) (h : 5*m ≤ 4*n) : rank m < rank n := by
  by_cases hm : m = 0
  · subst m
    exact lt_of_lt_of_le (by decide : rank 0 < rank 2) (rank_mono hn)
  have hp := Nat.pow_le_pow_left h 4
  norm_num [mul_pow] at hp
  have hl := log2_mono (show 2*m^4 ≤ n^4 by omega)
  rw [Nat.log2_two_mul (pow_ne_zero _ hm)] at hl
  unfold rank
  omega

theorem half_le_g (n : ℕ) : (1:ℝ) / 2 ≤ g n := by
  have h : (2:ℝ) ≤ rank n := by exact_mod_cast (show 2 ≤ rank n by unfold rank; omega)
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h
  unfold g
  linarith

theorem g_nonneg (n : ℕ) : 0 ≤ g n := (by norm_num : (0:ℝ) ≤ 1/2).trans (half_le_g n)

theorem g_le_one (n : ℕ) : g n ≤ 1 := sub_le_self _ (by positivity)

theorem g_mono : Monotone g := by
  intro m n h
  exact sub_le_sub_left (one_div_le_one_div_of_le (rank_pos m) (by exact_mod_cast rank_mono h)) 1

/-- Headroom at a child of order at most four fifths of its parent. -/
theorem g_gap {m n : ℕ} (hn : 2 ≤ n) (h : 5*m ≤ 4*n) :
    g m + 1/(25*(lg n : ℝ)^2) ≤ g n := by
  have hstep : (rank m : ℝ) + 1 ≤ rank n := by exact_mod_cast Nat.succ_le_of_lt (rank_drop hn h)
  have hr : (rank n : ℝ) ≤ 5 * (lg n : ℝ) := by exact_mod_cast rank_le n
  have hm : (rank m : ℝ) ≤ 5 * (lg n : ℝ) := by linarith
  have hd : (rank m : ℝ) * rank n ≤ 25*(lg n : ℝ)^2 := calc
    _ ≤ (5*(lg n : ℝ)) * (5*(lg n : ℝ)) := mul_le_mul hm hr (by positivity) (by positivity)
    _ = _ := by ring
  have hpos := mul_pos (rank_pos m) (rank_pos n)
  have hgap : 1/(25*(lg n : ℝ)^2) ≤ g n - g m := calc
    _ ≤ 1/((rank m : ℝ)*rank n) := one_div_le_one_div_of_le hpos hd
    _ ≤ ((rank n : ℝ) - rank m) / ((rank m : ℝ)*rank n) :=
      div_le_div_of_nonneg_right (by linarith only [hstep]) hpos.le
    _ = _ := by
      unfold g
      field_simp [(rank_pos m).ne', (rank_pos n).ne']
      ring
  exact le_sub_iff_add_le'.mp hgap

/-- Pay for two children, the duplicated bag of order `b`, and `q` peeled
pieces. Half of the gain pays for the bag and half pays for the pieces. -/
theorem budget_split {u w n b q : ℕ} {C : ℝ} (hC : 5000 ≤ C) (hn : 2 ≤ n)
    (hsum : u+w ≤ n+b) (hmax : 5*max u w ≤ 4*n)
    (hbag : b*(50*(lg n)^2) ≤ n) (hpieces : q*(lg n)^2 ≤ 100*n) :
    C*g u*u + C*g w*w + q ≤ C*g n*n := by
  let M := max u w
  let a : ℝ := n / (50*(lg n : ℝ)^2)
  have hk : 0 < (lg n : ℝ) := by exact_mod_cast (Nat.succ_pos _ : 0 < lg n)
  have hC0 : 0 ≤ C := by linarith
  have hb : (b : ℝ) ≤ a := (le_div_iff₀ (by positivity)).2 (by exact_mod_cast hbag)
  have hq : (q : ℝ) ≤ C*a := calc
    _ ≤ 100*(n : ℝ)/(lg n : ℝ)^2 := (le_div_iff₀ (by positivity)).2 (by exact_mod_cast hpieces)
    _ = 5000*a := by dsimp [a]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (by dsimp [a]; positivity)
  have hu : g u ≤ g M := g_mono (le_max_left ..)
  have hw : g w ≤ g M := g_mono (le_max_right ..)
  have hchild : C*g u*u + C*g w*w ≤ C*g M*((u : ℝ)+w) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hC0) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC0) (by positivity))
  have hsum' : (u : ℝ)+w ≤ (n : ℝ)+b := by exact_mod_cast hsum
  have hover : g M * b ≤ a := (mul_le_mul_of_nonneg_right (g_le_one M) (Nat.cast_nonneg b)).trans
    (by simpa only [one_mul] using hb)
  have hgain : g M*n + 2*a ≤ g n*n := calc
    _ = (g M + 1/(25*(lg n : ℝ)^2))*n := by dsimp [a]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (g_gap hn hmax) (Nat.cast_nonneg _)
  calc
    _ ≤ C*g M*((u : ℝ)+w) + C*a := add_le_add hchild hq
    _ ≤ C*g M*((n : ℝ)+b) + C*a := add_le_add
      (mul_le_mul_of_nonneg_left hsum' (mul_nonneg hC0 (g_nonneg M))) le_rfl
    _ = C*(g M*n + g M*b + a) := by ring
    _ ≤ C*(g M*n + 2*a) := mul_le_mul_of_nonneg_left (by linarith only [hover]) hC0
    _ ≤ C*(g n*n) := mul_le_mul_of_nonneg_left hgain hC0
    _ = _ := (mul_assoc ..).symm

end EG.Price
