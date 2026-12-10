import Submission.PeriodRows

/-! # Periodicity of the normalized stream indicators as functions on ℕ -/

namespace Erdos66.Stream.PeriodRows
open Finset

theorem normMask_periodic (C : Configuration) (hB : ∀ r,0 < C.B r)
    (p : ℕ → ℕ) (i j n : ℕ) : Function.Periodic (normMask C p i j n) (place C.B (width C i j)) := by
  intro a
  simpa [normMask] using weight_add_mul hB (slot C p i j) (width C i j) n a 1

theorem markedMask_periodic (C : Configuration) (hB : ∀ r,0 < C.B r)
    (p : ℕ → ℕ) (bad : ℕ → ℕ × ℕ → Prop) (i j n : ℕ) :
    Function.Periodic (markedMask C p bad i j n) (place C.B (width C i j)) := by
  classical
  intro a
  let P := place C.B (width C i j)
  have hU {r : ℕ} (hr : r∈shared C i j) : r < width C i j :=
    (mem_Ico.mp (mem_inter.mp hr).1).2.trans_le (le_max_left _ _)
  have h (r : ℕ) (hr : r∈shared C i j) :
      digit C.B ((a:ℤ)+P) r = digit C.B (a:ℤ) r ∧
      digit C.B ((n:ℤ)-(a+P)) r = digit C.B ((n:ℤ)-a) r := by
    constructor
    · simpa [P] using digit_add_mul hB (hU hr) (a:ℤ) 1
    · convert digit_add_mul hB (hU hr) ((n:ℤ)-a) (-1) using 2 <;> dsimp [P] <;> ring
  unfold markedMask markedWeight
  push_cast
  have eh : (∃ r∈shared C i j, bad r (digit C.B ((a:ℤ)+P) r,digit C.B ((n:ℤ)-(a+P)) r)) ↔
      (∃ r∈shared C i j, bad r (digit C.B (a:ℤ) r,digit C.B ((n:ℤ)-a) r)) :=
    exists_congr fun r => and_congr_right fun hr => by rw [(h r hr).1,(h r hr).2]
  simp only [P] at eh
  exact if_congr eh (by simpa using weight_add_mul hB (slot C p i j) (width C i j) n a 1) rfl

end Erdos66.Stream.PeriodRows
