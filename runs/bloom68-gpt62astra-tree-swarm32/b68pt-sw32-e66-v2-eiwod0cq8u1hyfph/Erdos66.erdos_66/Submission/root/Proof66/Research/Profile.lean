import FormalConjecturesUtil
/-! # A fractional convolution profile at the logarithmic scale

The normalized central binomial numbers form a probability kernel under Cauchy
products. Its first parameter-derivative transports the shifted harmonic numbers
to the ordinary harmonic numbers, controlling the square-root-weighted profile.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66Profile
open Filter Finset AdditiveCombinatorics
open scoped Topology
noncomputable section

def b (n : ℕ) : ℝ := (n.centralBinom : ℝ) / (4:ℝ)^n
def h (n : ℕ) : ℝ := ∑ a ∈ range n, ((a:ℝ)+1/2)⁻¹
def w (n : ℕ) : ℝ := b n * Real.sqrt (h n)
@[simp] theorem b_zero : b 0 = 1 := by norm_num [b]
@[simp] theorem h_zero : h 0 = 0 := by simp [h]
theorem b_pos (n : ℕ) : 0 < b n := by
  apply div_pos _ (pow_pos (by norm_num) _)
  exact_mod_cast n.centralBinom_pos
theorem b_rec (n : ℕ) : (n+1:ℝ)*b (n+1)=((n:ℝ)+1/2)*b n := by
  have hr : ((n:ℝ)+1) * ↑((n+1).centralBinom) = 2 * (2*(n:ℝ)+1)* ↑(n.centralBinom) := by
    exact_mod_cast n.succ_mul_centralBinom_succ
  rw [b,b,pow_succ]
  field_simp
  nlinarith
theorem h_rec (n : ℕ) : h (n+1) = h n + ((n:ℝ)+1/2)⁻¹ := by simp [h, sum_range_succ]
theorem bh_rec (n : ℕ) : (n+1:ℝ) * (h (n+1) * b (n+1)) =
   ((n:ℝ)+1/2) * (h n * b n) + b n := by
  rw [h_rec]
  calc
   _ = (h n + ((n:ℝ)+1/2)⁻¹) * (((n:ℝ)+1) * b (n+1)) := by ring
   _ = _ := by rw [b_rec]; field_simp [show (n:ℝ)+1/2 ≠ 0 by positivity]
/-- Shift the mass n+1 on the next antidiagonal onto its two predecessors. -/
theorem conv_step (f g : ℕ → ℝ) (n : ℕ) :
    ((n:ℝ)+1) * sumConv f g (n+1) =
    ∑ p ∈ antidiagonal n, ((((p.1:ℝ)+1)*f (p.1+1)) * g p.2 +
       f p.1 * (((p.2:ℝ)+1) * g (p.2+1))) := by
   rw [sumConv, Finset.mul_sum, Finset.sum_add_distrib]
   trans (∑ p ∈ antidiagonal (n+1), (p.1:ℝ)*f p.1*g p.2) +
      (∑ p ∈ antidiagonal (n+1), f p.1*((p.2:ℝ)*g p.2))
   · rw [← Finset.sum_add_distrib]
     apply Finset.sum_congr rfl
     intro p hp
     have he : (p.1:ℝ)+(p.2:ℝ) = (n:ℝ)+1 := by exact_mod_cast mem_antidiagonal.mp hp
     rw [←he]; ring
   · rw [Finset.Nat.sum_antidiagonal_succ (f:=fun p => (p.1:ℝ)*f p.1*g p.2),
         Finset.Nat.sum_antidiagonal_succ' (f:=fun p => f p.1*((p.2:ℝ)*g p.2))]
     simp

theorem bb_mass (n:ℕ) : sumConv b b n = 1 := by
  induction n with
  | zero => simp [sumConv]
  | succ n ih =>
    have hr := conv_step b b n
    simp only [b_rec] at hr
    have he : (∑ p ∈ antidiagonal n,
       ((((p.1:ℝ)+1/2) * b p.1) * b p.2 + b p.1 * (((p.2:ℝ)+1/2)*b p.2))) =
       ((n:ℝ)+1) * sumConv b b n := by
       rw [sumConv, mul_sum]; apply sum_congr rfl
       intro p hp; have ht : (p.1:ℝ)+(p.2:ℝ)=n := by exact_mod_cast mem_antidiagonal.mp hp
       rw [←ht]; ring
    rw [he, ih] at hr
    apply (mul_left_cancel₀ (by positivity : (n:ℝ)+1≠0)); simpa using hr

theorem bh_mass (n : ℕ) : sumConv (fun i => h i * b i) b n = (harmonic n : ℝ) := by
  induction n with
  | zero => simp [sumConv]
  | succ n ih =>
    have hr := conv_step (fun i => h i * b i) b n
    simp only [bh_rec,b_rec] at hr
    have he : (∑ p ∈ antidiagonal n,
       ((((p.1:ℝ)+1/2) * (h p.1*b p.1) + b p.1) * b p.2 +
       (h p.1*b p.1) * (((p.2:ℝ)+1/2)*b p.2))) =
       ((n:ℝ)+1) * sumConv (fun i => h i * b i) b n + sumConv b b n := by
       rw [sumConv,sumConv,mul_sum,←sum_add_distrib]; apply sum_congr rfl
       intro p hp; have ht : (p.1:ℝ)+(p.2:ℝ)=n := by exact_mod_cast mem_antidiagonal.mp hp
       rw [←ht]; ring
    rw [he,ih,bb_mass] at hr
    apply (mul_left_cancel₀ (by positivity : (n:ℝ)+1≠0))
    rw [hr, harmonic_succ]; push_cast; field_simp
theorem b_sq (n : ℕ) : ((n:ℝ)+1)*(b n)^2 ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    have hp : 0 < (n:ℝ)+1 := by positivity
    have hb : b (n+1) = ((n:ℝ)+1/2)*b n / ((n:ℝ)+1) := by
      apply (eq_div_iff hp.ne').2
      rw [mul_comm,b_rec]
    rw [hb, div_pow]
    calc
      _ ≤ ((n:ℝ)+1)*(b n)^2 := by
        rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hp)]
        have hn : 0 ≤ (n:ℝ) := by positivity
        nlinarith only [mul_nonneg hn (sq_nonneg (b n)),sq_nonneg (b n)]
      _ ≤ _ := ih

theorem h_mono : Monotone h := by
  apply monotone_nat_of_le_succ; intro n; rw [h_rec]; exact le_add_of_nonneg_right (by positivity)

theorem h_nonneg (n:ℕ) : 0 ≤ h n := by simpa using h_mono (Nat.zero_le n)

theorem h_le_succ (n:ℕ) : h n ≤ n+1 := by
  cases n with
  | zero => simp
  | succ n =>
    induction n with
    | zero => norm_num [h_rec]
    | succ n ih =>
      rw [h_rec, Nat.cast_succ (n+1)]
      have hz : (((n+1:ℕ):ℝ) + 1/2)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity : 0<((n+1:ℕ):ℝ)+1/2)]; push_cast; linarith
      linarith

theorem h_le_harmonic (n:ℕ) : h n ≤ harmonic n + 2 - 2 / ((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [h_rec, harmonic_succ, Nat.cast_succ]
    push_cast
    have hh : ((n:ℝ)+1/2)⁻¹ + 2 / (n+1+1:ℝ) ≤ ((n:ℝ)+1)⁻¹ + 2 / (n+1:ℝ) := by
      field_simp
      linarith
    linarith

theorem w_nonneg (n:ℕ) : 0 ≤ w n := mul_nonneg (b_pos n).le (Real.sqrt_nonneg _)
theorem w_le_one (n:ℕ) : w n ≤ 1 := by
  have ht := mul_le_mul_of_nonneg_right (h_le_succ n) (sq_nonneg (b n))
  have hq : (w n)^2 ≤ 1 := by
    rw [w, mul_pow, Real.sq_sqrt (h_nonneg _), mul_comm]
    exact ht.trans (b_sq n)
  nlinarith

theorem ww_upper (n:ℕ) : sumConv w w n ≤ h n := by
  calc
    _ ≤ ∑ p ∈ antidiagonal n, (b p.1*b p.2)*h n := by
      apply sum_le_sum; rintro ⟨i,j⟩ hij
      have e := mem_antidiagonal.mp hij
      have hi := h_mono (show i≤n by omega); have hj := h_mono (show j≤n by omega)
      have hh := mul_le_mul (Real.sqrt_le_sqrt hi) (Real.sqrt_le_sqrt hj)
                      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [←sq,Real.sq_sqrt (h_nonneg _)] at hh
      change (b i* _)*(b j*_) ≤ (b i*b j)*_
      nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (b_pos i).le (b_pos j).le)]
    _ = _ := by rw [←sum_mul]; change sumConv b b n*_ = _; simp [bb_mass]

theorem ww_lower (n:ℕ) : 2 * (harmonic n:ℝ) - h n ≤ sumConv w w n := by
  have h₁ := bh_mass n
  have h₂ : sumConv b (fun i => h i * b i) n = (harmonic n:ℝ) := by
    rw [←h₁, sumConv, sumConv,
      ← Finset.Nat.sum_antidiagonal_swap (f:=fun p => b p.1 * (h p.2 * b p.2))]
    simp only [Prod.fst_swap,Prod.snd_swap]; apply sum_congr rfl; intros; ring
  calc
    _ = ∑ p ∈ antidiagonal n, (b p.1*b p.2)*(h p.1+h p.2-h n) := by
      simp_rw [mul_sub,mul_add, sum_sub_distrib, sum_add_distrib, ←sum_mul]
      change _ = _ + _ - sumConv b b n * _
      rw [bb_mass,one_mul, two_mul]; nth_rw 1 [←h₁]; nth_rw 1 [←h₂]; rw [sumConv,sumConv]
      congr 2 <;> apply sum_congr rfl <;> intros <;> ring
    _ ≤ _ := by
      apply sum_le_sum; rintro ⟨i,j⟩ hij
      have e := mem_antidiagonal.mp hij
      have hi := h_mono (show i≤n by omega); have hj := h_mono (show j≤n by omega)
      have hh : h i + h j - h n ≤ Real.sqrt (h i)*Real.sqrt (h j) := by
        rcases le_total (h i) (h j) with hl | hl
        · calc _ ≤ h i := by linarith
               _ = Real.sqrt (h i) * Real.sqrt (h i) := by rw [Real.mul_self_sqrt (h_nonneg _)]
               _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) (Real.sqrt_nonneg _)
        · calc _ ≤ h j := by linarith
               _ = Real.sqrt (h j) * Real.sqrt (h j) := by rw [Real.mul_self_sqrt (h_nonneg _)]
               _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hl) (Real.sqrt_nonneg _)
      change (b i*b j)*_ ≤ (b i * _) * (b j * _)
      nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (b_pos i).le (b_pos j).le)]

theorem profile_error (n : ℕ) (hn : 0 < n) :
    Real.log n - 2 ≤ sumConv w w n ∧ sumConv w w n ≤ Real.log n + 3 := by
  have hl : Real.log n ≤ ↑(harmonic n) :=
    (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast n.le_succ)).trans
       (log_add_one_le_harmonic n)
  have h₁ := h_le_harmonic n
  have hz : 0 ≤ 2 / ((n:ℝ)+1) := by positivity
  constructor
  · linarith [ww_lower n]
  · linarith [harmonic_le_one_add_log n,ww_upper n]

theorem profile_limit :
    Tendsto (fun n:ℕ => sumConv w w n / Real.log n) atTop (𝓝 1) := by
  have hz : Tendsto (fun n:ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n:ℕ => 1 - 2 / Real.log n)
    (h:=fun n:ℕ => 1 + 3 / Real.log n)
  · simpa using (hz.const_div_atTop 2).const_sub 1
  · simpa using (hz.const_div_atTop 3).const_add 1
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hp : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    rw [← div_self hp.ne' (a:=Real.log n), ←sub_div]
    exact div_le_div_of_nonneg_right (profile_error n (by omega)).1 hp.le
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hp : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    rw [← div_self hp.ne' (a:=Real.log n), ←add_div]
    exact div_le_div_of_nonneg_right (profile_error n (by omega)).2 hp.le

end
end Erdos66Profile
