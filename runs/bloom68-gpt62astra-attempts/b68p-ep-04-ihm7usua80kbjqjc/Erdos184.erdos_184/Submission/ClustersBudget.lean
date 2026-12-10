import Submission.Interface

/-! Numerical allowances used in pruning the terminal set. The common unit
for the error terms is `w * k^975`. -/

namespace EG.Clustering

structure RouterBudget (k w s : ℕ) : Prop where
  pos : 0 < k
  square : w ≤ (k^600)^2
  packing : w ≤ k^45 * k^960
  coverLoss : ∀ u ≤ w, 2*k^960*u*Nat.log 2 u ≤ 2*(w*k^975)
  splitLoss : k^600*w ≤ w*k^975
  pruning : 8*(13*(w*k^975)) ≤ s*k^990

set_option exponentiation.threshold 2000 in
theorem scale_budget {k w s : ℕ} (hk : Scale k s) (hw : w ≤ 3*s) : RouterBudget k w s := by
  have hbig : 1002 ≤ k := calc
    1002 ≤ 2^10 := by decide
    _ ≤ 2^2000 := Nat.pow_le_pow_right (by decide) (by decide)
    _ ≤ k := hk.1
  have hpos : 0 < k := by omega
  have hvol : w ≤ k^1002 := calc
    w ≤ 3*s := hw
    _ ≤ k * k^1001 := Nat.mul_le_mul (by omega) hk.2.2
    _ = k^1002 := (pow_succ' k 1001).symm
  have hpow : w ≤ 2^(k*1002) := calc
    w ≤ k^1002 := hvol
    _ ≤ (2^k)^1002 := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2)).le _
    _ = _ := (Nat.pow_mul _ _ _).symm
  have hlog : Nat.log 2 w ≤ k^2 := calc
    _ ≤ Nat.log 2 (2^(k*1002)) := Nat.log_mono_right hpow
    _ = k*1002 := Nat.log_pow (by decide) _
    _ ≤ k^2 := by simpa only [pow_two] using Nat.mul_le_mul_left k hbig
  refine ⟨hpos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← pow_mul]; exact hvol.trans (Nat.pow_le_pow_right hpos (by decide))
  · rw [← pow_add]; exact hvol.trans (Nat.pow_le_pow_right hpos (by decide))
  · intro u hu
    calc
      _ ≤ 2*k^960*w*k^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) ((Nat.log_mono_right hu).trans hlog)
      _ = 2*(w*(k^960*k^2)) := by ac_rfl
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by decide)))
  · rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by decide))
  · have hmass : (8*13*3)*k^975 ≤ k^990 := calc
      _ ≤ k*k^975 := Nat.mul_le_mul_right _ (by omega)
      _ = k^976 := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right hpos (by decide)
    calc
      _ ≤ 8*(13*((3*s)*k^975)) := by gcongr
      _ = s*((8*13*3)*k^975) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hmass

end EG.Clustering
