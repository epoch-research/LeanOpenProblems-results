import FormalConjecturesUtil
/-! # Elementary bounds for walk counts in an almost-regular extracted graph. -/
namespace Erdos713.BoolNet

/-- When `D ≤ K*d`, normalized exceptional walks consisting of one bad two-step portion
or one prescribed collision have arbitrarily small density at the `sqrt(n)` degree scale. -/
theorem coarse_exception_lt {n d D K a j : ℕ} (hn : 0 < n) (hd : 0 < d) (hD : D ≤ K*d)
    (hnn : 2*(a*(K+1)^(j+1))*n < d^2) (hdd : 2*(a*(K+1)^(j+1)) < d) :
    a*(n^2*D^j + n*D^(j+1)) < n*d^(j+2) := by
  let E := a*(K+1)^(j+1)
  have h₀ : a * K^j ≤ E := by
    apply Nat.mul_le_mul_left
    calc K^j ≤ (K+1)^j := Nat.pow_le_pow_left (by omega) _
         _ ≤ (K+1)^(j+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₁ : a * K^(j+1) ≤ E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have h₂ : 2*(E*n^2*d^j) < n*d^(j+2) := by
    calc
      _ = (2*E*n) * (n*d^j) := by ring
      _ < d^2 * (n*d^j) := Nat.mul_lt_mul_of_pos_right hnn (by positivity)
      _ = _ := by ring
  have h₃ : 2*(E*n*d^(j+1)) < n*d^(j+2) := by
    calc
      _ = (2*E) * (n*d^(j+1)) := by ring
      _ < d*(n*d^(j+1)) := Nat.mul_lt_mul_of_pos_right hdd (by positivity)
      _ = _ := by ring
  calc
    _ ≤ a*(n^2*(K*d)^j+n*(K*d)^(j+1)) := by gcongr
    _ = (a*K^j)*(n^2*d^j) + (a*K^(j+1))*(n*d^(j+1)) := by ring
    _ ≤ E*(n^2*d^j)+E*(n*d^(j+1)) := by gcongr
    _ < _ := by rw [← mul_assoc E, ← mul_assoc E]; omega

/-- A single endpoint weight is bounded by `D^j` but total weight by `d^(j+1)`. -/
theorem coarse_small_atom {d D K a j : ℕ} (hd : 0 < d) (hD : D ≤ K*d)
    (ha : a*K^j < d) : a*D^j < d^(j+1) := by
  calc _ ≤ a*(K*d)^j := by gcongr
       _ = (a*K^j)*d^j := by ring
       _ < d*d^j := Nat.mul_lt_mul_of_pos_right ha (by positivity)
       _ = _ := by ring
end Erdos713.BoolNet
