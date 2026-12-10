import Mathlib

/-!
# An integer encoding of adjacent averaging gates

A gate indexed by `g` changes the two adjacent slots `g.castSucc` and `g.succ`.
The schedule is stored in forward (decoding) order. Its integer coefficients
are computed backwards, starting from observation of the zeroth output slot.
-/
namespace SumDistinctWalk

abbrev Slot (k : ℕ) := Fin (k+2)
abbrev Gate (k : ℕ) := Fin (k+1)

/-- Replace the two entries belonging to a gate by a common value. -/
def put {k : ℕ} {α : Type*} (g : Gate k) (x : Slot k → α) (v : α) : Slot k → α :=
  fun i => if i = g.castSucc ∨ i = g.succ then v else x i

/-- Consecutive gates have exactly one slot in common. -/
def Adj {k : ℕ} (g h : Gate k) : Prop := g.val+1 = h.val ∨ h.val+1 = g.val

/-- On reading the schedule backwards it starts at gate 0 and walks by unit steps. -/
def Good {k : ℕ} : List (Gate k) → Prop
  | [] => True
  | [g] => g = 0
  | g :: h :: t => Adj g h ∧ Good (h :: t)

/-- Adjoint observation coefficients, scaled by `2 ^ l.length`. -/
def coeff {k : ℕ} : List (Gate k) → Slot k → ℕ
  | [] => fun i => if i = 0 then 1 else 0
  | g :: l => put g (fun i => 2 * coeff l i) (coeff l g.castSucc + coeff l g.succ)

/-- Integer coefficient of each additive gate input in the same observation. -/
def weight {k : ℕ} : (l : List (Gate k)) → Fin l.length → ℕ
  | [], i => i.elim0
  | g :: l, i => Fin.cases (coeff l g.castSucc + coeff l g.succ)
      (fun j => 2 * weight l j) i

/-- For a signed word closing modulo `G`, the quotient equals the total charge. -/
def Charge {m : ℕ} (G : ℕ) (w : Fin m → ℕ) : Prop :=
  ∀ (e : Fin m → ℤ) (a : ℤ), (∀ i, -1 ≤ e i ∧ e i ≤ 1) →
    (∑ i, (w i : ℤ) * e i) = (G : ℤ) * a →
    (∑ i, e i) = a ∧ (a = 0 → ∀ i, e i = 0)

theorem coeff_le {k : ℕ} (l : List (Gate k)) (i : Slot k) : coeff l i ≤ 2 ^ l.length := by
  induction l generalizing i with
  | nil => simp [coeff]; split <;> omega
  | cons g l ih =>
    simp only [coeff, put, List.length_cons, pow_succ]
    split
    · have := ih g.castSucc; have := ih g.succ; omega
    · have := ih i; omega

theorem weight_le {k : ℕ} (l : List (Gate k)) (j : Fin l.length) : weight l j ≤ 2 ^ l.length := by
  induction l with
  | nil => exact j.elim0
  | cons g l ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [weight, Fin.cases_zero, List.length_cons, pow_succ, Nat.mul_two] using
        Nat.add_le_add (coeff_le l g.castSucc) (coeff_le l g.succ)
    · simpa [weight, pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left 2 (ih i)

theorem coeff_zero_pos {k : ℕ} (l : List (Gate k)) : 0 < coeff l 0 := by
  induction l with
  | nil => simp [coeff]
  | cons g l ih =>
    simp only [coeff, put]
    split
    next h =>
      rcases h with h | h <;> rw [← h] <;> omega
    next => omega

end SumDistinctWalk
