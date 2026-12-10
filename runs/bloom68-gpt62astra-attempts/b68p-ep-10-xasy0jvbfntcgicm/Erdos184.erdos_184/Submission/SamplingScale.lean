import Submission.Core
import Submission.SamplingTests
import Submission.Hierarchy

/-! The finite sampling bounds on the concrete log-density and fault scales.
The result works for the hierarchy's rank envelope or for any `D^10 ≤ n`. -/

open Finset Filter
open scoped Classical
namespace EGSolve.Sampling
open Hierarchy

/-- `n` fits into the candidate-list encoding at `q = Q n`. -/
theorem order_bits {n : ℕ} (h : Scales n) : n ≤ 2^(Q n) := by
  have hq := h.q_large
  by_cases hn : n ≤ 16
  · exact hn.trans (show 2^4 ≤ (2:ℕ)^Q n from Nat.pow_le_pow_right (by decide) (by omega))
  have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr h.n_pos
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h16 : (2:ℝ)^4 ≤ n := by exact_mod_cast (show 2^4 ≤ n by omega)
  have hz : 2 ≤ Real.log (n:ℝ) := by
    have hh := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at hh; norm_num at hh; linarith
  let z := Real.log (n:ℝ)
  have h2 : 2*z ≤ z^2 := by dsimp [z]; nlinarith [mul_nonneg (by linarith : 0 ≤ Real.log n) (sub_nonneg.mpr hz)]
  have h4 : z^2 ≤ z^4 := pow_right_mono₀ (by dsimp [z]; linarith) (by decide)
  have hl := (h2.trans h4).trans (log_pow_le_Q n)
  have hmain : Real.log (n:ℝ) ≤ (Q n:ℝ) * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) (Q n))
    dsimp [z] at hl; linarith
  rw [← Real.log_pow] at hmain
  exact_mod_cast (Real.log_le_log_iff hnp (by positivity)).mp hmain

theorem bits_with_margin {q : ℕ} (hq : 256 ≤ q) : 16*(testBits q+q+1) ≤ q^20 := by
  have hq' : 1 ≤ q := by omega
  have h₁ : 16*(testBits q+q+1) ≤ 256*q^2 := by
    unfold testBits; nlinarith [Nat.le_pow (a := q) (by decide : 0 < 2)]
  calc _ ≤ 256*q^2 := h₁
       _ ≤ q*q^2 := Nat.mul_le_mul_right _ hq
       _ = q^3 := by ring
       _ ≤ _ := pow_right_mono₀ hq' (by decide : 3 ≤ 20)

theorem bits_le_rank {q : ℕ} (hq : 256 ≤ q) : 16*testBits q ≤ q^20 :=
  (show 16*testBits q ≤ 16*(testBits q+q+1) by omega).trans (bits_with_margin hq)

theorem anchor_slack {n d : ℕ} (h : Scales n) (hd : n ≤ Q n*d) : 16*(Q n)*(K n) ≤ d := by
  let q := Q n
  have hq : 16 ≤ q := by have := h.q_large; dsimp [q]; omega
  have hq' : 1 ≤ q := by omega
  have hh : 16*q^2 ≤ q^4 := calc
    _ ≤ q*q^2 := Nat.mul_le_mul_right _ hq
    _ = q^3 := by ring
    _ ≤ q^4 := pow_right_mono₀ hq' (by decide : 3 ≤ 4)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < q)
  calc q*(16*q*K n) = (16*q^2)*K n := by ring
       _ ≤ q^4*K n := Nat.mul_le_mul_right _ hh
       _ ≤ n := by simpa [q,mul_comm] using k_upper n
       _ ≤ q*d := hd

theorem envelope_le_K {n : ℕ} (h : Scales n) : topDegree n ≤ K n := by
  have hq := two_le_Q n
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 10^9*(Q n)^12)).trans h.k_large

theorem tenth_le_K {n D : ℕ} (h : Scales n) (hD : D^10 ≤ n) : D ≤ K n := by
  have hq := two_le_Q n
  have hq' : 1 ≤ Q n := by omega
  have hm : 1 ≤ topDegree n := hq'.trans (Q_le_topDegree n)
  have hsmall : 2*(Q n)^4 ≤ K n := calc
    _ ≤ 10^9*(Q n)^12 := Nat.mul_le_mul (by decide) (pow_right_mono₀ hq' (by decide : 4 ≤ 12))
    _ ≤ 10^9*(Q n)^12 * topDegree n := Nat.le_mul_of_pos_right _ hm
    _ ≤ _ := h.k_large
  by_contra! hn
  have hnK : n ≤ (K n)^2 := h.k_lower.trans (by simpa [sq] using Nat.mul_le_mul_right (K n) hsmall)
  have hlt : (K n)^2 < D^2 := Nat.pow_lt_pow_left hn (by decide)
  have hle : D^2 ≤ D^10 := pow_right_mono₀ (by omega) (by decide : 2 ≤ 10)
  omega

end EGSolve.Sampling
