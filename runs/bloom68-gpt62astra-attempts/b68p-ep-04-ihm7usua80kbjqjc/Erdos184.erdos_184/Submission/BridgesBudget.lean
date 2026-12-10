import Submission.Interface

/-! Scale estimates for the truncated edge families. Here `r` is the number
of labels, `n` the number of distinct pairs being considered. -/

namespace EG.BridgeConstruction

structure Budget (k s r n : ℕ) : Prop where
  pos : 0 < k
  threshold : k^850 ≤ s
  marksRate : 2048*n ≤ k^700
  discrepancy : 32*n*k^700 ≤ k^850
  removal : n*k^850 ≤ s
  load : r*k^700 ≤ k^750

set_option exponentiation.threshold 2000 in
theorem budget {k s r n : ℕ} (hk : Scale k s) (hr : r ≤ k^45) (hn : n ≤ r*r) : Budget k s r n := by
  have hbig : 2048 ≤ k := calc
    2048 = 2^11 := by decide
    _ ≤ 2^2000 := Nat.pow_le_pow_right (by decide) (by decide)
    _ ≤ k := hk.1
  have hp : 0 < k := by omega
  have hn' : n ≤ k^90 := calc
    _ ≤ k^45*k^45 := hn.trans (Nat.mul_le_mul hr hr)
    _ = _ := (pow_add k 45 45).symm
  have hc : 2048*n ≤ k^91 := calc
    _ ≤ k*k^90 := Nat.mul_le_mul hbig hn'
    _ = _ := (pow_succ' k 90).symm
  refine ⟨hp, (Nat.pow_le_pow_right hp (by decide : 850 ≤ 1000)).trans hk.2.1,
    hc.trans (Nat.pow_le_pow_right hp (by decide)), ?_, ?_, ?_⟩
  · calc
      _ ≤ k^91*k^700 := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right n (by decide : 32 ≤ 2048)).trans hc)
      _ = k^791 := (pow_add k 91 700).symm
      _ ≤ _ := Nat.pow_le_pow_right hp (by decide)
  · calc
      _ ≤ k^90*k^850 := Nat.mul_le_mul_right _ hn'
      _ = k^940 := (pow_add k 90 850).symm
      _ ≤ _ := (Nat.pow_le_pow_right hp (by decide : 940 ≤ 1000)).trans hk.2.1
  · calc
      _ ≤ k^45*k^700 := Nat.mul_le_mul_right _ hr
      _ = k^745 := (pow_add k 45 700).symm
      _ ≤ _ := Nat.pow_le_pow_right hp (by decide)

end EG.BridgeConstruction
