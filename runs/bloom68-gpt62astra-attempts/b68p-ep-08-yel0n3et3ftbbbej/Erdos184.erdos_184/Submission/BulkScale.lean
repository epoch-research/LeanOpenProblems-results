import Submission.Core

/-! Absorb the cut and hub logarithms at the exact exponent `19/10`. Keeping a factor
`2^j` as the unit of scale lets the combinatorial argument use only natural powers. -/
namespace EG.Bulk

/-- For all orders beyond an explicit absolute threshold the dyadic estimates imply the
claimed real-power estimate, with no leading constant. -/
theorem bulk_scale (n : ℕ) (hn : 2^(180*400) ≤ n) :
    ∃ j r : ℕ, r = 2^j ∧ 100 ≤ r ∧ n ≤ r^180 ∧ n.log2 ≤ 180*r ∧
      ((100000*r^341 : ℕ) : ℝ) ≤ (n : ℝ)^(19/10 : ℝ) := by
  let k := n.log2 / 180
  let q := 2^k
  let r := 2^(k+1)
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos (Nat.zero_lt_two)) hn).ne'
  have huge : 180*400 ≤ n.log2 := (Nat.le_log2 (k := 180*400) hn0).mpr hn
  have hlo : 400 ≤ k := by dsimp [k]; omega
  have k1 : k*180 ≤ n.log2 := by dsimp [k]; omega
  have k2 : n.log2+1 ≤ (k+1)*180 := by dsimp [k]; omega
  have qlo : 2^400 ≤ q := Nat.pow_le_pow_right (by decide) hlo
  have qbig : 100000*2^341 ≤ q := (by decide : 100000*2^341 ≤ (2:ℕ)^400).trans qlo
  have hr : r = 2*q := by simp [r,q,pow_succ,Nat.mul_comm]
  have qn : q^180 ≤ n := calc
    _ = 2^(k*180) := (Nat.pow_mul ..).symm
    _ ≤ n := (Nat.le_log2 hn0).mp k1
  have nh : n ≤ r^180 := calc
    n ≤ 2^(n.log2+1) := Nat.lt_log2_self.le
    _ ≤ 2^((k+1)*180) := Nat.pow_le_pow_right (by decide) k2
    _ = _ := Nat.pow_mul ..
  have hk : k+1 ≤ r := Nat.lt_two_pow_self.le
  refine ⟨k+1,r,rfl,?_,nh,by omega,?_⟩
  · rw [hr]; omega
  have err : 100000*r^341 ≤ q^342 := calc
    _ = (100000*2^341)*q^341 := by rw [hr,mul_pow]; ring
    _ ≤ q*q^341 := Nat.mul_le_mul_right _ qbig
    _ = _ := by ring
  calc
    _ ≤ ((q^342 : ℕ) : ℝ) := by exact_mod_cast err
    _ = ((q^180 : ℕ) : ℝ)^(19/10 : ℝ) := by
      simp only [Nat.cast_pow]
      rw [←Real.rpow_natCast_mul (by positivity)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast qn) (by norm_num)

end EG.Bulk
