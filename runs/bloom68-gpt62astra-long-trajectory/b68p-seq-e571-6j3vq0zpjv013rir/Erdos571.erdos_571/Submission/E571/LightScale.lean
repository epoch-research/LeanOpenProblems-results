import Submission.E571.Interfaces

/-! Real-power comparison for the window density. -/
namespace E571.Light

lemma density_scale {k : ℕ} (hk : 1 ≤ k) {s A : ℝ} (hs' : s < 1) (hA : 0 < A)
    (L d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n D : ℕ), 0 < n →
      C * (n : ℝ) ^ (1/((k : ℝ)+1-s)) ≤ D → d ≤ D ∧ 0 < D ∧
        (L : ℝ)*n*(A*(2*(D : ℝ))^(1+s)) < (D : ℝ)^(k+2) := by
  let q : ℝ := k+1-s
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hq : 1 ≤ q := by dsimp [q]; linarith
  have hq' : 0 < q := by linarith
  let H := (L : ℝ)*A*(2 : ℝ)^(1+s)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let C := (d : ℝ) + H + 1
  have hc : 1 ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hC : 0 < C := by linarith
  have hdC : (d : ℝ) ≤ C := by dsimp [C]; linarith
  have hHC : H < C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨C,hC,?_⟩
  intro n D hn hscale
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hfactor : 1 ≤ (n : ℝ)^(1/q) := Real.one_le_rpow hn' (by positivity)
  have hcD : C ≤ D := (le_mul_of_one_le_right hC.le hfactor).trans hscale
  have hdD : d ≤ D := by exact_mod_cast hdC.trans hcD
  have hD : (0 : ℝ) < D := hC.trans_le hcD
  refine ⟨hdD,by exact_mod_cast hD,?_⟩
  have hcq : C ≤ C^q := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hc hq
  have hpow : H*n < (D : ℝ)^q := calc
    H*n < C*n := mul_lt_mul_of_pos_right hHC hn0
    _ ≤ C^q*n := mul_le_mul_of_nonneg_right hcq hn0.le
    _ = (C * (n : ℝ)^(1/q))^q := by rw [Real.mul_rpow hC.le (by positivity),one_div,Real.rpow_inv_rpow hn0.le hq'.ne']
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hscale hq'.le
  calc
    (L : ℝ)*n*(A*(2*(D : ℝ))^(1+s)) = (H*n)*(D : ℝ)^(1+s) := by rw [Real.mul_rpow (by norm_num) hD.le]; dsimp [H]; ring
    _ < (D : ℝ)^q * (D : ℝ)^(1+s) := mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hD _)
    _ = _ := by rw [← Real.rpow_add hD,← Real.rpow_natCast]; congr 1; dsimp [q]; push_cast; ring

end E571.Light
