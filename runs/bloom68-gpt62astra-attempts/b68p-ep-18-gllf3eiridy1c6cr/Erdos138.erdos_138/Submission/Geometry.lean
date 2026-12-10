import Submission.Interfaces
import Submission.GeometryDigits
import Submission.GeometryRadius

/-! # Sum-of-squares radius for the quotient-key chart -/

namespace VDW

open DigitGeometry Filter

/-- The digit budget is `4 n^140 (C^(n^40))²`. In its base-two exponent
one extra power of `n` absorbs both the fixed `C` and the polynomial factor. -/
private lemma chart_height {C n : ℕ} (hn : 2*C + 142 ≤ n) :
    height (D n) (Base C n) (K n) ≤ B n := by
  have hn1 : 0 < n := by omega
  have h1 : 1 ≤ n^40 := pow_pos hn1 _
  have h40 : n ≤ n^40 := Nat.le_self_pow (by decide) n
  have hexp : 2 + n*140 + C*n^40*2 ≤ n^41 := calc
    _ ≤ 2*n^40 + n^40*140 + C*n^40*2 := by omega
    _ = (2*C + 142) * n^40 := by ring
    _ ≤ n * n^40 := Nat.mul_le_mul_right _ hn
    _ = n^41 := (pow_succ' n 40).symm
  calc
    height (D n) (Base C n) (K n) = 2^2 * n^140 * (C^(n^40))^2 := by
      unfold height D K Base
      ring
    _ ≤ 2^2 * (2^n)^140 * ((2^C)^(n^40))^2 := by
      gcongr <;> exact Nat.lt_two_pow_self.le
    _ = 2^(2 + n*140 + C*n^40*2) := by simp only [pow_add, pow_mul]
    _ ≤ B n := Nat.pow_le_pow_right (by decide) hexp

/-- On each progression the digit radius is quadratic within every key fiber,
with positive leading numerator and denominator shared by all the fibers. -/
theorem digit_shape : GeometryGoal := by
  intro C hC
  filter_upwards [eventually_ge_atTop (2*C + 142)] with n hn
  have hn1 : 0 < n := by omega
  have hk : 0 < K n := pow_pos hn1 _
  have hd : 0 < D n := pow_pos hn1 _
  have hb : 0 < Base C n := pow_pos (by omega) _
  have hB := chart_height hn
  let rad (x : Fin (N C n)) : Fin (B n + 1) :=
    ⟨energy (digits C n x), Nat.lt_succ_of_le ((energy_le hk (digits_le hb x)).trans hB)⟩
  refine ⟨rad, ?_⟩
  apply finite_shape hk hd hb hB (fun v j ↦ key C n (point C n v j))
    (fun v j ↦ digits C n (point C n v j))
  · intro v j
    exact digits_le hb _
  · intro v
    exact (digits_injective C n).comp (point_injective v)
  · intro v s t r j hst hrj h₁ h₂
    exact digits_lockstep hb v hst hrj h₁ h₂

end VDW
