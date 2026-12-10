import Submission.EGBase

/-! # Numerical parameters for logarithmic thinning -/
namespace EG.Thin

def threshold (M : ℕ) := 32*(M.log2+8)

/-- An explicit logarithmic threshold for both local estimates. -/
theorem threshold_ok (M : ℕ) : 256 ≤ threshold M ∧ 4*(8*threshold M*(16*M)) ≤ 4^(threshold M) ∧
    ((16*M:ℕ):ℝ)^2 ≤ Real.exp ((threshold M:ℝ)/8) := by
  let n := M.log2+8
  have n8 : 8 ≤ n := by dsimp [n]; omega
  have ht : threshold M = 32*n := rfl
  have h16 : 16*M ≤ 2^n := calc
    _ ≤ 2^4 * 2^(M.log2+1) := Nat.mul_le_mul_left 16 Nat.lt_log2_self.le
    _ ≤ _ := by rw [←pow_add]; apply Nat.pow_le_pow_right (by decide); dsimp [n]; omega
  have hM : M ≤ 2^n := (Nat.le_mul_of_pos_left M (by decide : 0<16)).trans h16
  have h₁ : n ≤ 2^n := Nat.lt_two_pow_self.le
  rw [ht]; refine ⟨by omega,?_,?_⟩
  · calc _ = 2^14*(n*M) := by ring
         _ ≤ 2^14*(2^n*2^n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ hM)
         _ = 2^(14+(n+n)) := by simp [pow_add]
         _ ≤ 2^(32*n) := Nat.pow_le_pow_right (by decide) (by omega)
         _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  · have h := Nat.pow_le_pow_left h16 2
    have h' : ((16*M:ℕ):ℝ)^2 ≤ (2:ℝ)^(n*2) := by rw [pow_mul]; exact_mod_cast h
    calc _ ≤ (2:ℝ)^(n*2) := h'
         _ ≤ (Real.exp 1)^(n*2) := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
         _ ≤ _ := by rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith

private theorem growth (k : ℕ) (hk : 50 ≤ k) : (262144*(k+3))^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ]; refine le_trans ?_ (Nat.mul_le_mul_right 2 ih); nlinarith

/-- The candidate proof's very first scale already suffices; no increase of `2^50`. -/
theorem near_threshold {D : ℕ} (hd : 2^50 ≤ D) : 2*(1024*threshold (D^4)) ≤ D.sqrt := by
  have hd0 : D ≠ 0 := by norm_num at hd; omega
  have hk : 50 ≤ D.log2 := (Nat.le_log2 hd0).mpr hd
  have hD : D^4 < 2^((D.log2+1)*4) := by rw [pow_mul]; exact Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)
  have hlog := (Nat.log2_lt (pow_ne_zero _ hd0)).mpr hD
  apply Nat.le_sqrt.mpr
  have h1 : 2*(1024*threshold (D^4)) ≤ 262144*(D.log2+3) := calc
    _ = 65536*((D^4).log2+8) := by unfold threshold; ring
    _ ≤ 65536*(((D.log2+1)*4)+8) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog.le _)
    _ = _ := by ring
  simpa [pow_two] using (Nat.mul_le_mul h1 h1).trans ((by simpa [pow_two] using growth D.log2 hk : (262144*(D.log2+3))*(262144*(D.log2+3)) ≤ 2^D.log2).trans (Nat.log2_self_le hd0))

end EG.Thin
