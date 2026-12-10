import Submission.EG.Toolbox

/-! # Smaller-side charges in a disjoint search tree -/

namespace EG.Buffer

/-- A part pays a vertex only when that vertex is in the smaller side. -/
def charge (v : ℕ) := v * Nat.log 2 v

theorem charge_le {v n : ℕ} (hv : v ≤ n) : charge v ≤ lg n * v := by
  rw [charge, Nat.mul_comm]
  apply Nat.mul_le_mul_right
  rw [lg,Nat.log2_eq_log_two]
  exact (Nat.log_mono_right hv).trans (Nat.le_succ _)

/-- Telescoping, the sum of smaller orders in a round is at most `n * lg n`,
even when a cut has an additional discarded set. -/
theorem charge_split {v k t : ℕ} (hsum : k+t ≤ v) (hhalf : 2*k ≤ v) (hk : 0 < k) :
    charge k + charge t + k ≤ charge v := by
  have hd : Nat.log 2 k + 1 ≤ Nat.log 2 v := by
    simpa only [Nat.mul_comm 2 k,Nat.log_mul_base Nat.one_lt_two hk.ne'] using
      Nat.log_mono_right (b := 2) hhalf
  have ht : Nat.log 2 t ≤ Nat.log 2 v := Nat.log_mono_right (by omega)
  calc
    _ = k*(Nat.log 2 k+1) + t*Nat.log 2 t := by unfold charge; ring
    _ ≤ k*Nat.log 2 v + t*Nat.log 2 v := Nat.add_le_add (Nat.mul_le_mul_left k hd) (Nat.mul_le_mul_left t ht)
    _ ≤ charge v := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hsum

/-- The two child density tests cannot both fail. `a` scales the edge count;
`c` is the scaled edge allowance per charged smaller-side vertex. -/
theorem dense_side {a c d v k t e f g : ℕ} (hsum : k+t ≤ v)
    (hdrop : charge k + charge t + k ≤ charge v)
    (hloss : a*e ≤ a*f + a*g + c*k) (hd : d*v + c*charge v < a*e) :
    d*k + c*charge k < a*f ∨ d*t + c*charge t < a*g := by
  by_contra! h
  have hv := Nat.mul_le_mul_left d hsum
  have hc := Nat.mul_le_mul_left c hdrop
  simp only [Nat.mul_add] at hv hc
  omega

end EG.Buffer
