import Submission.Core

/-! Power arithmetic for the degree threshold in an almost regular host. -/
namespace E571

/-- Convert a counting obstruction `d^(l+3) ≤ n A E`, `E ≤ C (2Kd)^(1+e)`
into the strict density threshold with excess `1 / (l+2-e)`. -/
theorem path_threshold (l : ℕ) (e : ℝ) (_he0 : 0 ≤ e) (he1 : e < 1) (K A : ℕ) (hK : 0 < K)
    (H : ℝ) (hH : 0 < H) : ∃ C : ℝ, 0 < C ∧ ∀ n d E : ℕ, 0 < n → 0 < d →
      C * (n : ℝ) ^ (1 / ((l : ℝ)+2-e)) ≤ d → d^(l+3) ≤ n*A*E →
      H * ((2*K*d : ℕ) : ℝ)^(1+e) < E := by
  let a := (l : ℝ)+2-e
  have ha : 0 < a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) l]
  let B := (A : ℝ) * H * ((2*K : ℕ) : ℝ)^(1+e)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨(B+1)^(1/a), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro n d E hn hd hC hcount
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hC' : ((B+1)*(n : ℝ))^(1/a) ≤ d := by rw [Real.mul_rpow (by positivity) hn'.le]; exact hC
  have hpow : (B+1)*(n : ℝ) ≤ (d : ℝ)^a := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hC' ha.le
    rwa [← Real.rpow_mul (by positivity),one_div_mul_cancel (ne_of_gt ha),Real.rpow_one] at h
  by_contra! hE
  have hE' : (E : ℝ) ≤ H * (((2*K : ℕ) : ℝ)^(1+e) * (d : ℝ)^(1+e)) := by
    rw [← Real.mul_rpow (Nat.cast_nonneg _) hd'.le, ← Nat.cast_mul]; exact hE
  have count' : (d : ℝ)^(l+3) ≤ (n : ℝ)*A*E := by exact_mod_cast hcount
  have hle : (d : ℝ)^a * (d : ℝ)^(1+e) ≤ (B*n) * (d : ℝ)^(1+e) := calc
    _ = (d : ℝ)^(l+3) := by rw [← Real.rpow_add hd',show a+(1+e) = (l+3 : ℕ) by dsimp [a]; push_cast; ring,Real.rpow_natCast]
    _ ≤ _ := count'
    _ ≤ (n : ℝ)*A*(H * (((2*K : ℕ) : ℝ)^(1+e) * (d : ℝ)^(1+e))) := mul_le_mul_of_nonneg_left hE' (by positivity)
    _ = _ := by dsimp [B]; ring
  have h := (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hd' (1+e))).1 hle
  nlinarith only [h,hpow,hn']

end E571
