import Std.Sat.CNF
import Mathlib.Tactic

/-! Signed literals with compile-time Boolean constants. -/
set_option autoImplicit true

namespace Hexshort
open Std.Sat

/-- Literal before folding the support units. -/
inductive L where
  | fixed (b : Bool)
  | var (id : Nat) (b : Bool)
  deriving Inhabited

namespace L

def flip : L → L
  | .fixed b => .fixed !b
  | .var i b => .var i !b

def Holds (v : Nat → Bool) : L → Prop
  | .fixed b => b = true
  | .var i b => v i = b

@[simp] theorem holds_flip (v) (l : L) : (l.flip).Holds v ↔ ¬ l.Holds v := by
  cases l with
  | fixed b => cases b <;> simp [Holds, flip]
  | var i b => cases b <;> cases h : v i <;> simp [Holds, flip,h]

/-- Negation of the condition that the literal has the prescribed truth value. -/
def mismatch (b : Bool) (l : L) := if b then l.flip else l

@[simp] theorem holds_mismatch (v) (b) (l : L) :
    (mismatch b l).Holds v ↔ ¬ (l.Holds v ↔ b = true) := by
  cases b <;> simp [mismatch, Classical.not_not]

/-- A true constant emits a harmless tautology, false contributes no literal. -/
def emit : L → CNF.Clause Nat
  | .fixed true => [(0,true),(0,false)]
  | .fixed false => []
  | .var i b => [(i,b)]

@[simp] theorem eval_emit (v) (l : L) : (emit l).eval v = true ↔ l.Holds v := by
  cases l with
  | fixed b => cases b <;> cases h : v 0 <;> simp [Holds,emit,CNF.Clause.eval,h]
  | var i b => simp [Holds,emit,CNF.Clause.eval]

def clause (ls : List L) : CNF.Clause Nat := ls.flatMap emit

@[simp] theorem eval_clause (v) (ls : List L) : (clause ls).eval v = true ↔ ∃ l ∈ ls, l.Holds v := by
  simp only [clause,CNF.Clause.eval,List.any_eq_true,List.mem_flatMap]
  constructor
  · rintro ⟨x,⟨l,hl,hx⟩,h⟩
    exact ⟨l,hl,(eval_emit v l).mp (List.any_eq_true.mpr ⟨x,hx,h⟩)⟩
  · rintro ⟨l,hl,h⟩
    obtain ⟨x,hx,hv⟩ := List.any_eq_true.mp ((eval_emit v l).mpr h)
    exact ⟨x,⟨l,hl,hx⟩,hv⟩

end L
end Hexshort
