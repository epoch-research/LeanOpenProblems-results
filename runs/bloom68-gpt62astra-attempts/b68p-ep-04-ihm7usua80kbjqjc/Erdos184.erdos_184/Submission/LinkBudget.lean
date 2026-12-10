import Submission.Interface

/-! Numerical margins for greedy routing. -/

namespace EG.Linking

/-- At most `k^200` vertices can have internal degree at least a quarter of
`k^960`. A ball growing by that quarter at each step exceeds the cluster
volume by radius `k^50`, leaving room for both port edges in the length budget. -/
structure Budget (k w : ℕ) : Prop where
  saturated : ∀ z, z * (k^960 / 4) ≤ 2 * (k^1050 * k^60) → z ≤ k^200
  ports : k^200 + k^760 < k^930
  slack : k^960 / 4 + k^200 + k^960 / 4 ≤ k^960
  volume : w < k^50 * (k^960 / 4)
  length : 2 * k^50 + 2 ≤ k^60

set_option exponentiation.threshold 2000 in
theorem budget {k w s : ℕ} (hk : Scale k s) (hw : w ≤ 3*s) : Budget k w := by
  have hbig : 4 ≤ k := calc
    4 = 2^2 := by decide
    _ ≤ 2^2000 := Nat.pow_le_pow_right (by decide) (by decide)
    _ ≤ k := hk.1
  have hp : 0 < k := by omega
  have hp' : 1 < k := by omega
  have hquarter : k^959 ≤ k^960 / 4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    exact (Nat.mul_le_mul_left _ hbig).trans_eq (pow_succ k 959).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply Nat.le_of_mul_le_mul_right (c := k^959) _ (Nat.pow_pos hp)
    calc
      z*k^959 ≤ z*(k^960 / 4) := Nat.mul_le_mul_left _ hquarter
      _ ≤ 2*(k^1050*k^60) := hz
      _ ≤ k*k^1110 := (Nat.mul_le_mul (by omega : 2 ≤ k) (pow_add k 1050 60).symm.le)
      _ = k^1111 := (pow_succ' k 1110).symm
      _ ≤ k^1159 := Nat.pow_le_pow_right hp (by decide)
      _ = k^200*k^959 := pow_add k 200 959
  · calc
      k^200 + k^760 ≤ 2*k^760 := by rw [two_mul]; gcongr; decide
      _ ≤ k*k^760 := Nat.mul_le_mul_right _ (by omega)
      _ = k^761 := (pow_succ' k 760).symm
      _ < k^930 := Nat.pow_lt_pow_right hp' (by decide)
  · have hsmall := (Nat.pow_le_pow_right hp (by decide : 200 ≤ 959)).trans hquarter
    omega
  · calc
      w ≤ 3*s := hw
      _ ≤ k*k^1001 := Nat.mul_le_mul (by omega) hk.2.2
      _ = k^1002 := (pow_succ' k 1001).symm
      _ < k^1009 := Nat.pow_lt_pow_right hp' (by decide)
      _ = k^50*k^959 := pow_add k 50 959
      _ ≤ _ := Nat.mul_le_mul_left _ hquarter
  · have hpos := Nat.pow_pos hp (n := 50)
    calc
      2*k^50 + 2 ≤ 4*k^50 := by omega
      _ ≤ k*k^50 := Nat.mul_le_mul_right _ hbig
      _ = k^51 := (pow_succ' k 50).symm
      _ ≤ _ := Nat.pow_le_pow_right hp (by decide)

end EG.Linking
