import Mathlib

/-! # Euclidean quotas on a path for a balanced rational-density tree -/
namespace BC.Quota
open Finset

def q (n d i : ℕ) := i*d/(n+1)
def rem (n d i : ℕ) := i*d%(n+1)
def leaves (n d : ℕ) (i : Fin (n+1)) := q n d (i+1) - q n d i + (if i = 0 then 1 else 0)

theorem q_mono (n d : ℕ) : Monotone (q n d) := fun _ _ h ↦ Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

@[simp] theorem rem_last (n d : ℕ) : rem n d (n+1) = 0 := by simp [rem]
@[simp] theorem rem_zero (n d : ℕ) : rem n d 0 = 0 := by simp [rem]

theorem rem_le (n d i : ℕ) : rem n d i ≤ n+1 := (Nat.mod_lt _ (Nat.succ_pos n)).le

theorem leaves_sum (n d : ℕ) : ∑ i, leaves n d i = d+1 := by
  simp only [leaves,sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ q n d (i+1) - q n d i), sum_range_tsub (q_mono n d)]
  simp [q]

theorem credit_eq (n d : ℕ) (i : Fin (n+1)) :
    rem n d ((i:ℕ)+1) + (if i = 0 then 0 else n+1-rem n d i) + leaves n d i * (n+1) = n+1+d := by
  have h0 := Nat.mod_add_div ((i:ℕ)*d) (n+1)
  have h1 := Nat.mod_add_div (((i:ℕ)+1)*d) (n+1)
  have hq := congrArg ((n+1)*·) (Nat.sub_add_cancel (q_mono n d (Nat.le_succ (i:ℕ))))
  change rem n d i + (n+1)*q n d i = _ at h0
  change rem n d ((i:ℕ)+1) + (n+1)*q n d ((i:ℕ)+1) = _ at h1
  rw [show ((i:ℕ)+1)*d = (i:ℕ)*d + d by ring] at h1
  rw [Nat.mul_add, Nat.succ_eq_add_one] at hq
  have hrem := rem_le n d i
  rw [leaves, Nat.mul_comm _ (n+1), Nat.mul_add]
  split_ifs with he
  · subst i; simp only [Fin.val_zero, rem_zero, zero_mul, zero_add, add_zero, mul_one] at *; omega
  · simp only [Nat.mul_zero,Nat.add_zero]; omega

/-- Contribution arriving from the rightmost cut `i+1`, with the missing
terminal cut carrying remainder zero. -/
theorem right_sum (n d : ℕ) (v : Fin (n+1)) :
    ∑ i : Fin n, (if v = i.castSucc then rem n d ((i:ℕ)+1) else 0) = rem n d ((v:ℕ)+1) := by
  calc
    _ = ∑ i : Fin (n+1), (if v = i then rem n d ((i:ℕ)+1) else 0) := by
      rw [Fin.sum_univ_castSucc]; simp
    _ = _ := by simp

/-- Contribution from the leftmost cut `i`, omitting the missing initial cut. -/
theorem left_sum (n d : ℕ) (v : Fin (n+1)) :
    ∑ i : Fin n, (if v = i.succ then n+1-rem n d ((i:ℕ)+1) else 0) =
      (if v = 0 then 0 else n+1-rem n d v) := by
  calc
    _ = ∑ i : Fin (n+1), (if v = i then (if i = 0 then 0 else n+1-rem n d i) else 0) := by
      rw [Fin.sum_univ_succ]; simp
    _ = _ := by simp

end BC.Quota
