import Submission.HullTables
import Submission.TurnBounds

/-! # Local integer checks for the polygonal chains -/
namespace Torus97
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def uncertainty : ℤ := 10^50

def midX (j : ℕ) : ℤ := (mid j).x
def midY (j : ℕ) : ℤ := (mid j).y

def localCheck (j : ℕ) : Bool :=
  let p := mid j
  let q := mid (j+1)
  let r := mid (j+2)
  let u := q.x - p.x
  let v := q.y - p.y
  let U := r.x - q.x
  let V := r.y - q.y
  let E := uncertainty
  let i := (posAt j)
  decide ((2*E * (|u|+|v|+|U|+|V|) + 2*(2*E)^2 < u*V-v*U) ∧
    (if j < 2048 then 2*E < u else 2*E < -u) ∧ i < 4096 ∧ rawAt i = j)


end Torus97

namespace Torus97
/-- Binary recursion keeps the stack shallow during kernel checking of a block. -/
def certCheck (p : ℕ → Bool) : ℕ → ℕ → Bool
| 0, j => p j
| n+1, j => certCheck p n j && certCheck p n (j+2^n)

theorem certCheck_sound (p : ℕ → Bool) {n j : ℕ} (h : certCheck p n j = true)
    {k : ℕ} (hk : j ≤ k) (hl : k < j+2^n) : p k = true := by
  induction n generalizing j with
  | zero => have e : k = j := by simp only [pow_zero] at hl; omega
            rw [e]; exact h
  | succ n ih =>
    simp only [certCheck, Bool.and_eq_true] at h
    rw [pow_succ] at hl
    by_cases hb : k < j+2^n
    · exact ih h.1 hk hb
    · exact ih h.2 (by omega) (by omega)

def sectionCheck (b : ℕ) : Bool := certCheck localCheck 6 (b*64)
end Torus97
