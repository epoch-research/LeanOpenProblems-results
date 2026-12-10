import Submission.Proof66.Work66.Signing

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Real Filter
open scoped Topology
namespace Erdos66.Window

/-- Number of possible tags reserved at the birth of a slot, allowing two doublings. -/
def tagCap (r : ℕ) := 2^(r+2)

/-- Error allowance for one anti-diagonal character correlation. -/
def signAllowance (r : ℕ) : ℝ := 10 * (r+3) * sqrt (tagCap r)

theorem tagCap_pos (r : ℕ) : 0 < tagCap r := by unfold tagCap; positivity

theorem tagCap_mono : Monotone tagCap := by
  intro a b h
  unfold tagCap
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem signAllowance_nonneg (r : ℕ) : 0 ≤ signAllowance r := by
  unfold signAllowance
  positivity

theorem signAllowance_mono : Monotone signAllowance := by
  intro a b h
  unfold signAllowance
  gcongr
  exact tagCap_mono h

theorem sign_window_count {r k : ℕ} (hk : k ≤ r) :
    2 * ((2*(2*tagCap r+1)*(tagCap r+1)^2*2^k:ℕ):ℝ) *
      exp (-(signAllowance r)^2/(2*tagCap r)) < 1 := by
  let N := tagCap r
  have hN : (1:ℕ) ≤ N := tagCap_pos _
  have hkN : 2^k ≤ N := by
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hnum : 2 * (2 * (2*N+1)*(N+1)^2*2^k) ≤ 2^(6+4*(r+2)) := by
    calc
      2 * (2 * (2*N+1)*(N+1)^2*2^k) ≤ 2 * (2 * (3*N)*(2*N)^2*N) := by
        gcongr <;> omega
      _ ≤ 2^6*N^4 := by ring_nf; omega
      _ = _ := by simp only [N,tagCap,pow_add,pow_mul,Nat.mul_comm 4 (r+2)]
  have hrealN : (0:ℝ) < N := by exact_mod_cast hN
  have hnum' : 2 * ((2*(2*N+1)*(N+1)^2*2^k:ℕ):ℝ) ≤ (2:ℝ)^(6+4*(r+2)) := by exact_mod_cast hnum
  have hh : 2 * ((2*(2*N+1)*(N+1)^2*2^k:ℕ):ℝ) ≤ exp (6+4*(r+2)) := calc
    _ ≤ _ := hnum'
    _ ≤ (exp 1)^(6+4*(r+2)) := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = _ := by rw [← Real.exp_nat_mul]; norm_cast; ring
  have heq : -(signAllowance r)^2/(2*tagCap r) = -(50 * (r+3:ℝ)^2) := by
    unfold signAllowance
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt (show (0:ℝ)<tagCap r from hrealN)]
    ring
  rw [heq]
  calc
    _ ≤ exp (6+4*(r+2)) * exp (-(50*(r+3:ℝ)^2)) :=
      mul_le_mul_of_nonneg_right hh (exp_pos _).le
    _ = exp (6+4*(r+2) + -(50*(r+3:ℝ)^2)) := (Real.exp_add _ _).symm
    _ < 1 := by
      apply Real.exp_lt_one_iff.mpr
      have h : (0:ℝ) ≤ r := by positivity
      nlinarith [sq_nonneg (r:ℝ)]

end Erdos66.Window
