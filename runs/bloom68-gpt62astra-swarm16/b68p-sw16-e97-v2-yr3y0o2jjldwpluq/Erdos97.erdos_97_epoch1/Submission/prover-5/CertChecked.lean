import Submission.NumCheck

/-! # The checked integer inequalities in matrix notation -/
namespace E97Cert
open E97Arith

def HC (i : Fin 56) : ℤ := ∑ k, H i k * C k
def LC (i : Fin 56) : ℤ := ∑ k, L i k * C k

private theorem ah (i : Fin 56) : AH i = HC i := by
  simpa only [su_eq_sum, HC, H, C] using (checked_all i).2.2.2.1
private theorem al (i : Fin 56) : AL i = LC i := by
  simpa only [su_eq_sum, LC, L, C] using (checked_all i).2.2.2.2.1

theorem hIntH (i : Fin 56) : ∑ j, |H i j| ≤ 6 := by
  simpa only [su_eq_sum, H] using (checked_all i).1
theorem hIntL (i : Fin 56) : ∑ j, |L i j| ≤ 6 := by
  simpa only [su_eq_sum, L] using (checked_all i).2.1
theorem hIntK (i : Fin 56) : ∑ j, |U i j| ≤ 2^37 * 2^120 := by
  rw [show (2:ℤ)^37 * 2^120 = 2^157 by norm_num]
  simpa only [su_eq_sum, U] using (checked_all i).2.2.1

theorem hIntF (i : Fin 56) : IF i = (HC i)^2 + 3*(LC i)^2 - 4*((2:ℤ)^96)^2 := by
  rw [← ah, ← al]; exact (checked_all i).2.2.2.2.2.1
theorem hIntJ (i j : Fin 56) : IJ i j = 2*HC i*H i j + 6*LC i*L i j := by
  rw [← ah, ← al]; exact (checked_all i).2.2.2.2.2.2.1 j

theorem hIntErr (i : Fin 56) : 4 * (∑ j, |(if i = j then (2:ℤ)^120 * 2^96 else 0) -
      ∑ k, U i k * IJ k j|) ≤ 2^120 * 2^96 := by
  have hh : ∑ j, |(if i = j then (2:ℤ)^120 * 2^96 else 0) - ∑ k, U i k * IJ k j| ≤ 2^214 := by
    rw [show (2:ℤ)^120 * 2^96 = 2^216 by norm_num]
    simpa only [su_eq_sum, prod_eq, Fin.val_inj, U, IJ] using (checked_all i).2.2.2.2.2.2.2.1
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℤ) ≤ 4)).trans (by norm_num)
theorem hIntRes (i : Fin 56) : |∑ j, U i j * IF j| * 2^71 ≤ 2^120 * ((2:ℤ)^96)^2 := by
  have hh : |∑ j, U i j * IF j| ≤ 2^241 := by
    simpa only [U, IF, su_eq_sum] using (checked_all i).2.2.2.2.2.2.2.2
  exact (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℤ) ≤ 2^71)).trans (by norm_num)
end E97Cert
