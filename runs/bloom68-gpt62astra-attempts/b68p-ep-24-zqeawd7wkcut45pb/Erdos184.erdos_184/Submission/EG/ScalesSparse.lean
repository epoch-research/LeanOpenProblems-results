import Submission.EG.ScalesBasic

/-! # The two integer sparse cutoffs and their price

`eventually_sparse_bounds` bounds both sources of error by **any** fixed
positive multiple of `s/(log log s)^4`. `SparseBounds.dup_nat` accounts for
the natural-number division used by `sparse_order_reduction`.
-/

namespace EG.Scales
open Filter Real
noncomputable section

def rawQ (s : ℝ) : ℝ := s / (r₀ s)^(1/3 : ℝ)
def rawB (s : ℝ) : ℝ := s / (r₀ s)^(1/5 : ℝ)
def q (s : ℝ) : ℕ := ⌊rawQ s⌋₊
def b (s : ℝ) : ℕ := ⌊rawB s⌋₊
/-- Edge budget at the **initial** scale, with a base-two logarithm. -/
def m₀ (s : ℝ) : ℝ := s^2 * logb 2 s / r₀ s
/-- Unit of additive error in either ledger. -/
def err (s : ℝ) : ℝ := s / (y s)^4

theorem initial_edge_budget {s : ℕ} (hs : 0 < s) :
    ((s : ℝ) / r₀ s) * s * s.log2 ≤ m₀ s := by
  have hr := r₀_pos (by exact_mod_cast hs : 0 < (s : ℝ))
  unfold m₀
  calc _ ≤ ((s : ℝ) / r₀ s) * s * logb 2 s := by gcongr; exact log2_le_logb s
       _ = _ := by ring

theorem rawB_eq_cap {s : ℝ} (hs : 0 < s) : rawB s = cap s := by
  unfold rawB cap
  rw [div_r₀_pow hs]; ring_nf

private theorem raw_ratio {s : ℝ} (hs : 0 < s) :
    rawQ s * (r₀ s)^(2/15 : ℝ) = rawB s := by
  have hr := r₀_pos hs
  have eq : (r₀ s)^(1/3 : ℝ) = (r₀ s)^(1/5 : ℝ) * (r₀ s)^(2/15 : ℝ) := by
    rw [← rpow_add hr]; norm_num
  unfold rawQ rawB
  rw [eq]; field_simp

/-- Includes factor-two lower bounds; in particular no division by a
vanishing floor is hidden in the sparse estimates. -/
structure Rounded (s : ℝ) : Prop where
  two_le : 2 ≤ q s
  eight_mul : 8*q s ≤ b s
  q_lower : rawQ s / 2 ≤ q s
  q_upper : (q s : ℝ) ≤ rawQ s
  b_lower : rawB s / 2 ≤ b s
  b_upper : (b s : ℝ) ≤ cap s

theorem eventually_rounded : ∀ᶠ s : ℝ in atTop, Rounded s := by
  have hgap := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/15)).comp tendsto_r₀).eventually_ge_atTop 8
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_y.eventually_ge_atTop 1, hgap,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually_ge_atTop 2] with s hs hy hg hh
  have hsp : 0 < s := by linarith
  have hr := r₀_pos hsp
  have hqpos : 0 < rawQ s := div_pos hsp (rpow_pos_of_pos hr _)
  have hbpos : 0 < rawB s := div_pos hsp (rpow_pos_of_pos hr _)
  have hq : 2 ≤ q s := by
    apply Nat.le_floor
    calc (↑(2 : ℕ) : ℝ) ≤ s^(1/2 : ℝ) := hh
         _ ≤ rawQ s := by
           rw [rawQ, div_r₀_pow hsp]
           exact rpow_le_rpow_of_exponent_le hs.le (by linarith [ε_le_one hy])
  have hqu : (q s : ℝ) ≤ rawQ s := Nat.floor_le hqpos.le
  have hqb : 8*q s ≤ b s := by
    apply Nat.le_floor
    rw [Nat.cast_mul, Nat.cast_ofNat, ← raw_ratio hsp, mul_comm (rawQ s)]
    exact mul_le_mul hg hqu (by positivity) (by positivity)
  have hq' : (2 : ℝ) ≤ q s := by exact_mod_cast hq
  have hb' : (2 : ℝ) ≤ b s := by exact_mod_cast (show 2 ≤ b s by omega)
  have hqf : rawQ s < q s + (1 : ℝ) := Nat.lt_floor_add_one _
  have hbf : rawB s < b s + (1 : ℝ) := Nat.lt_floor_add_one _
  exact ⟨hq, hqb, by linarith, hqu, by linarith, (Nat.floor_le hbpos.le).trans_eq (rawB_eq_cap hsp)⟩

/-- Exact error exponents, before simplifying to the induction's error unit. -/
theorem sparse_prices {s : ℝ} (hs : 1 < s) (h : Rounded s) :
    m₀ s / ((q s : ℝ)+1) ≤ s * logb 2 s / (r₀ s)^(2/3 : ℝ) ∧
    8*s*q s / b s ≤ 16*s/(r₀ s)^(2/15 : ℝ) := by
  have hsp : 0 < s := by linarith
  have hr := r₀_pos hsp
  have hl : 0 ≤ logb 2 s := div_nonneg (log_pos hs).le (log_pos (by norm_num)).le
  have hden : (r₀ s)^(2/3 : ℝ) * (r₀ s)^(1/3 : ℝ) = r₀ s := by rw [← rpow_add hr]; norm_num
  have hbpos : (0 : ℝ) < b s := by
    have := h.two_le; have := h.eight_mul
    exact_mod_cast (show 0 < b s by omega)
  constructor
  · apply (div_le_iff₀ (by positivity)).2
    calc m₀ s = (s * logb 2 s / (r₀ s)^(2/3 : ℝ)) * rawQ s := by
           unfold m₀ rawQ
           rw [div_mul_div_comm, hden]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity)
  · apply (div_le_div_iff₀ hbpos (rpow_pos_of_pos hr _)).2
    have hratio : (q s : ℝ) * (r₀ s)^(2/15 : ℝ) ≤ 2 * b s := calc
      _ ≤ rawQ s * (r₀ s)^(2/15 : ℝ) := by gcongr; exact h.q_upper
      _ = rawB s := raw_ratio hsp
      _ ≤ _ := by linarith [h.b_lower]
    linarith only [mul_le_mul_of_nonneg_left hratio (by linarith : 0 ≤ 8*s)]

/-- The unrounded sparse price and order errors are both `o(err s)`. -/
theorem eventually_price_errors {η : ℝ} (hη : 0 < η) : ∀ᶠ s : ℝ in atTop,
    s * logb 2 s / (r₀ s)^(2/3 : ℝ) ≤ η * err s ∧
    16*s/(r₀ s)^(2/15 : ℝ) ≤ η * err s := by
  have hl₂ : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_y.eventually_gt_atTop 0,
    eventually_absorb (1/(η*log 2)) 1 4 (by norm_num : (0 : ℝ) < 2/3),
    eventually_absorb (16/η) 0 4 (by norm_num : (0 : ℝ) < 2/15)] with s hs hy hc hd
  have hsp : 0 < s := by linarith
  have hr := r₀_pos hsp
  have hp : logb 2 s * (y s)^4 ≤ η * (r₀ s)^(2/3 : ℝ) := by
    rw [rpow_one] at hc
    unfold logb
    rw [div_mul_eq_mul_div, div_le_iff₀ hl₂]
    have hfactor := mul_le_mul_of_nonneg_right hc (mul_pos hη hl₂).le
    field_simp at hfactor ⊢
    linarith only [hfactor]
  have hd' : 16 * (y s)^4 ≤ η * (r₀ s)^(2/15 : ℝ) := by
    rw [rpow_zero, mul_one, div_mul_eq_mul_div, div_le_iff₀ hη] at hd
    linarith
  unfold err
  rw [← mul_div_assoc]
  constructor <;> apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  · linarith only [mul_le_mul_of_nonneg_left hp hsp.le]
  · linarith only [mul_le_mul_of_nonneg_left hd' hsp.le]

structure SparseBounds (s η : ℝ) : Prop extends Rounded s where
  cycle_fee : m₀ s / ((q s : ℝ)+1) ≤ η * err s
  duplication : 8*s*q s / b s ≤ η * err s

theorem eventually_sparse_bounds {η : ℝ} (hη : 0 < η) : ∀ᶠ s : ℝ in atTop, SparseBounds s η := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_rounded, eventually_price_errors hη] with s hs h he
  exact ⟨h, (sparse_prices hs h).1.trans he.1, (sparse_prices hs h).2.trans he.2⟩

/-- Drop-in bound on the natural-number overrun in `Sparse.orderSum`. -/
theorem SparseBounds.dup_nat {s : ℕ} {η : ℝ} (h : SparseBounds s η) :
    ((8*s*q s / b s : ℕ) : ℝ) ≤ η * err s := by
  apply Nat.cast_div_le.trans
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h.duplication

end
end EG.Scales
