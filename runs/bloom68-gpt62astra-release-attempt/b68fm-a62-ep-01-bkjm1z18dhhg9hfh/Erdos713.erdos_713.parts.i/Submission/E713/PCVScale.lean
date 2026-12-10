import Submission.E713.PrismUpperDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Scaling the paired estimate with constant row fibers and linear-in-degree
resource fibers. All powers below the square have a strict margin. -/
namespace Erdos713Partial.Prism.PCV

lemma scale {n D : ℝ} (hn : 1 ≤ n) (ht : D ≤ n^(1/2+1/100 : ℝ)) :
    n*(3+(5*D+1)) + n^(3/2+1/32 : ℝ)*Real.sqrt (3*(3+1+(5*D+1))) ≤ 15*n^(19/10 : ℝ) := by
  have hp : 0 < n := by linarith
  have hd : D ≤ n^(3/5 : ℝ) := ht.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  have h1 := Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 3/5)
  have lin : 3+(5*D+1) ≤ 9*n^(3/5 : ℝ) := by linarith only [hd,h1]
  have root : Real.sqrt (3*(3+1+(5*D+1))) ≤ 6*n^(3/10 : ℝ) := by
    apply Real.sqrt_le_iff.mpr; refine ⟨by positivity,?_⟩
    rw [mul_pow,← Real.rpow_mul_natCast hp.le]
    norm_num; linarith only [hd,h1]
  have hL : n * n^(3/5 : ℝ) ≤ n^(19/10 : ℝ) := calc
    _ = n^(1+3/5 : ℝ) := by rw [Real.rpow_add hp,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hQ : n^(3/2+1/32 : ℝ)*n^(3/10 : ℝ) ≤ n^(19/10 : ℝ) := by
    rw [← Real.rpow_add hp]; exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  exact (add_le_add (mul_le_mul_of_nonneg_left lin hp.le) (mul_le_mul_of_nonneg_left root (by positivity))).trans
    (by linarith only [hL,hQ])

end Erdos713Partial.Prism.PCV
