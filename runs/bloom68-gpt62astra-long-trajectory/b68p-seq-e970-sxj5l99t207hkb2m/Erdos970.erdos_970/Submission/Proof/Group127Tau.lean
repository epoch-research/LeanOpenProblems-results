import Submission.Proof.Surplus127
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Average divisor cost of a cofactor prefix

Double count `(f,e)` by the divisor `e`, **not** by a pointwise upper bound
for `τ(f)`. Positive prefixes of length zero contribute zero. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Real
noncomputable section

theorem sum_tau (v : ℕ) :
    (∑ f ∈ Ioc 0 v, (f.divisors.card : ℝ)) ≤ v*(1+log v) := by
  classical
  let I := Ioc 0 v
  have eqn (f : ℕ) (hf : f ∈ I) : f.divisors = I.filter (· ∣ f) := by
    ext e; obtain ⟨hf0,hfv⟩ := mem_Ioc.mp hf
    simp only [Nat.mem_divisors,mem_filter]; constructor
    · exact fun ⟨h,_⟩ => ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos h hf0,(Nat.le_of_dvd hf0 h).trans hfv⟩,h⟩
    · exact fun h => ⟨h.2,(show f≠0 by omega)⟩
  calc _ = ∑ f ∈ I, ∑ e ∈ I, if e ∣ f then (1:ℝ) else 0 := by
             apply sum_congr rfl; intro f hf; rw [eqn f hf,← sum_filter]; simp
       _ = ∑ e ∈ I, ∑ f ∈ I, if e ∣ f then (1:ℝ) else 0 := sum_comm
       _ ≤ ∑ e ∈ I, (v:ℝ)*(e:ℝ)⁻¹ := by
             apply sum_le_sum; intro e _; rw [← sum_filter]; simp only [sum_const,nsmul_eq_mul,mul_one]
             change ((mult (Ioc 0 v) e).card : ℝ) ≤ _; rw [card_mult_prefix,← div_eq_mul_inv]; exact Nat.cast_div_le
       _ = (v:ℝ)*(harmonic v:ℚ) := by
             have hI : I = Icc 1 v := by ext x; simp [I]; omega
             rw [← mul_sum,harmonic_eq_sum_Icc,hI]; simp
       _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log v) (Nat.cast_nonneg _)

end
end Erdos970.Research.Group127
