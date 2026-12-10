import Submission.Proof.BinPrice1
import Submission.Proof.Shelf15

/-! Explicit consumption of the 500-bin first and exponential width moments.
Each coarse cell is subdivided into `N` finer cells. The unit slice is cut off
a coarse cell early, so the three logarithmic floors do not cross `t=1`. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace GridPrice1
open Finset Real BinPrice1
noncomputable section

/-- Use half width strictly inside the first unit. -/
def clipped (W : ℕ → ℝ) (k : ℕ) : ℝ := if k < 499 then 1/2 else W k

private lemma blocks (N K : ℕ) (f : ℕ → ℝ) : ∑ s ∈ range (K*N),f s =
    ∑ k ∈ range K,∑ j ∈ range N,f (k*N+j) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

private lemma correction (W : ℕ → ℝ) (K : ℕ) (hK : 499 ≤ K) (hsmall : ∀ k < 499, W k = 1) :
    (∑ k ∈ range K, (clipped W k * (((k:ℝ)+1)/500))/500) =
    (∑ k ∈ range K,(W k * (((k:ℝ)+1)/500))/500) - 499/2000 := by
  let g (k : ℕ) : ℝ := (((k:ℝ)+1)/500)/500/2
  have split (k : ℕ) : (clipped W k * (((k:ℝ)+1)/500))/500 =
      (W k * (((k:ℝ)+1)/500))/500 - (if k < 499 then g k else 0) := by
    by_cases h : k < 499
    · simp only [clipped,h,if_true,hsmall _ h,g]; ring
    · simp [clipped,h]
  simp_rw [split]
  rw [sum_sub_distrib,←sum_filter]
  have hr : (range K).filter (· < 499) = range 499 := by ext k; simp; omega
  have hval : (∑ k ∈ range 499,g k) = 499/2000 := by
    simp only [g,←sum_div,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
    norm_num
  rw [hr,hval]

private lemma point (W : ℕ → ℝ) (N k j : ℕ) (hN : 100 ≤ N) (hj : j < N)
    (hn : 0 ≤ W k) (hs : k < 499 → W k = 1) :
    clipped W ((k*N+j)/N) * rho (((k*N+j:ℕ)+4:ℝ)/(500*N)) ≤
      clipped W k*(((k:ℝ)+1)/500) + (2/1000)*(W k * exp (2*(k:ℝ)/500)) := by
  let x : ℝ := (((k*N+j:ℕ):ℝ)+4)/(500*N)
  have hn' : 0 < N := by omega
  have hm : (50000:ℝ) ≤ 500*N := by exact_mod_cast (show 50000 ≤ 500*N by omega)
  have hm' : 0 < (500:ℝ)*N := by positivity
  have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj.le
  rw [show (k*N+j)/N = k by rw [Nat.mul_comm k, Nat.mul_add_div hn', Nat.div_eq_of_lt hj,add_zero]]
  change clipped W k * rho x ≤ _
  have hd : x ≤ ((k:ℝ)+1)/500 + 4/(500*N) := by
    dsimp only [x]; push_cast
    apply (div_le_iff₀ hm').mpr
    rw [add_mul,div_mul_cancel₀ _ hm'.ne']; linarith
  have h4 : (4:ℝ)/(500*N) ≤ 8/100000 := by
    rw [div_le_iff₀ hm']; linarith
  have ht : 2*x ≤ 2*(k:ℝ)/500 + 1/200 := by linarith
  have hec : exp (1/200) ≤ 101/100 := (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have he : exp (2*x) ≤ exp (2*(k:ℝ)/500)*(101/100) :=
    (exp_le_exp.mpr ht).trans (by rw [exp_add]; exact mul_le_mul_of_nonneg_left hec (exp_pos _).le)
  have he' : 1 ≤ exp (2*(k:ℝ)/500) := one_le_exp (by positivity)
  have hc : 0 ≤ clipped W k ∧ clipped W k ≤ W k := by
    by_cases h : k < 499
    · rw [clipped,if_pos h,hs h]; norm_num
    · simp [clipped,h,hn]
  have hr : rho x ≤ x+(19/10000)*exp (2*x) := Erdos970.Shelf15.rho_le x
  calc
    _ ≤ clipped W k * (x+(19/10000)*exp (2*x)) := mul_le_mul_of_nonneg_left hr hc.1
    _ ≤ clipped W k*(((k:ℝ)+1)/500) + (8/100000)*clipped W k +
          (19/10000)*(clipped W k*(exp (2*(k:ℝ)/500)*(101/100))) := by
      have hxx : x ≤ ((k:ℝ)+1)/500+8/100000 := by linarith
      have H1 := mul_le_mul_of_nonneg_left hxx hc.1
      have H2 := mul_le_mul_of_nonneg_left he hc.1
      linarith
    _ ≤ _ := by
      have wx : W k ≤ W k * exp (2*(k:ℝ)/500) := by simpa using mul_le_mul_of_nonneg_left he' hn
      have cx := mul_le_mul_of_nonneg_right hc.2 (exp_pos (2*(k:ℝ)/500)).le
      nlinarith [mul_nonneg hn (exp_pos (2*(k:ℝ)/500)).le]

/-- Fully discrete shell price from the two finite width moments on 500-bin
coarse cells. The extra fine-grid endpoint displacement is included explicitly. -/
theorem normalized (W : ℕ → ℝ) (N K : ℕ) (hN : 100 ≤ N) (hK : 499 ≤ K)
    (hn : ∀ k < K, 0 ≤ W k) (hsmall : ∀ k < 499,W k = 1)
    (hM : (∑ k ∈ range K,(W k * (((k:ℝ)+1)/500))/500) ≤ 758/1000)
    (hE : (∑ k ∈ range K,(W k * exp (2*(k:ℝ)/500))/500) ≤ 15) :
    (∑ s ∈ range (K*N), clipped W (s/N) * rho (((s:ℝ)+4)/(500*N)) / (500*N)) ≤ 539/1000 := by
  have hn' : 0 < N := by omega
  let D k := clipped W k*(((k:ℝ)+1)/500) + (2/1000)*(W k * exp (2*(k:ℝ)/500))
  rw [blocks N K]
  calc
    _ ≤ ∑ k ∈ range K, ∑ _j ∈ range N,D k/(500*N) := by
      apply sum_le_sum; intro k hk; apply sum_le_sum; intro j hj
      exact div_le_div_of_nonneg_right (point W N k j hN (mem_range.mp hj) (hn k (mem_range.mp hk)) (hsmall k)) (by positivity)
    _ = ∑ k ∈ range K,D k/500 := by
      apply sum_congr rfl; intro k _; simp [nsmul_eq_mul]; field_simp
    _ = (∑ k ∈ range K,clipped W k*(((k:ℝ)+1)/500)/500) + (2/1000)*
          (∑ k ∈ range K,(W k * exp (2*(k:ℝ)/500))/500) := by
      rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro k _; unfold D; ring
    _ ≤ _ := by rw [correction W K hK hsmall]; linarith

/-- The retained strict margin over the one-third root-split threshold. -/
theorem saving (cost : ℝ) (h : cost ≤ 539/1000) :
    2 / (log 2 + 1/2) + 5/1000 < 2 - exp (-Real.eulerMascheroniConstant)*cost := by
  have hu := (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right Erdos970.Shelf15.mertens_le (by norm_num : (0:ℝ) ≤ 539/1000))
  have hl : (0.693:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hc : 2/(log 2 + 1/2) < (1.677:ℝ) := by rw [div_lt_iff₀ (by linarith)]; linarith
  linarith

end
end GridPrice1
