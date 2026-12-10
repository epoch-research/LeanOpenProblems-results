import Submission.AuxDefs
import Submission.OddCycle
import Submission.OddPairs

namespace DSS

open Matrix

private theorem oddCycle_blockTest (k : ℕ) :
    BlockTest (OddCycle.matrix (2*k+1)) (Fin.last _) := by
  intro u hint hbox
  apply OddPairs.fin_block k u
  · exact fun i ↦ hint i.castSucc (Fin.castSucc_ne_last i)
  · intro i
    simpa only [OddCycle.mulVec_apply, OddCycle.rotate_castSucc] using hbox i.castSucc
  · simpa only [OddCycle.mulVec_apply, finRotate_last] using hbox (Fin.last _)

/-- A binomial bound on the interval `[0,1]`. -/
private theorem pow_near_one {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    (1+x)^n ≤ 1 + (2:ℚ)^n * x := by
  have hbound (l : ℕ) : (1+x)^l ≤ (2:ℚ)^l :=
    pow_le_pow_left₀ (by linarith) (by linarith) l
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    calc
      (1+x)^(n+1) = (1+x)^n + (1+x)^n * x := by rw [pow_succ]; ring
      _ ≤ (1 + (2:ℚ)^n * x) + (2:ℚ)^n * x :=
        add_le_add ih (mul_le_mul_of_nonneg_right (hbound n) hx)
      _ = _ := by rw [pow_succ]; ring

private theorem oddCycle_power_bound (n : ℕ) :
    (1 + (1/2:ℚ)^(2*(n+2)+1))^n ≤ 9/8 := by
  have h := pow_near_one (x := (1/2:ℚ)^(2*(n+2)+1)) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) n
  have hdim : 2*(n+2)+1 = n + (n+5) := by omega
  have hscale : (2:ℚ)^n * (1/2)^(2*(n+2)+1) = (1/2)^(n+5) := by
    rw [hdim, pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  rw [hscale] at h
  have hs : (1/2:ℚ)^(n+5) ≤ (1/2:ℚ)^3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  norm_num at hs
  linarith

/-- An odd cyclic block with uniform column sum, the strict block test,
and determinant sufficiently close to one for the given power. -/
theorem exists_block (n : ℕ) :
    ∃ (b : ℕ) (p : Fin b) (Q : Matrix (Fin b) (Fin b) ℚ),
      ColSum Q (3/2) ∧ BlockTest Q p ∧ 0 < Q.det ∧ Q.det ^ n ≤ 9/8 := by
  have hdet : (OddCycle.matrix (2*(n+2)+1)).det = 1 + (1/2:ℚ)^(2*(n+2)+1) := by
    rw [OddCycle.det_succ, pow_mul]
    norm_num
  refine ⟨2*(n+2)+1, Fin.last _, OddCycle.matrix _, OddCycle.colSum _,
    oddCycle_blockTest _, ?_, ?_⟩
  · rw [hdet]
    positivity
  · rw [hdet]
    exact oddCycle_power_bound n

end DSS
