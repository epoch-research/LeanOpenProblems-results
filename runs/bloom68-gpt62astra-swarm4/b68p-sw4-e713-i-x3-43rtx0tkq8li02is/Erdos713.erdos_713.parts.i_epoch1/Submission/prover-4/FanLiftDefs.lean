import Submission.FanDefs

/-! # Macro incidence diagram for lifting the fan -/
namespace Erdos713.Fan
inductive MLine | plain (l : Line) | aux (g : Row × Fin 2) | wb | wc deriving DecidableEq, Fintype
abbrev MV := Bundle ⊕ MLine

def guardLine (g : Guard) : MLine := match rowOf g, colOf g with
  | i,.z₁ => .aux (i,0)
  | i,.z₂ => .aux (i,1)
  | .b,.w => .wb
  | .c,.w => .wc
  | _,.w => .plain .uvw

/-- The right label groups that need to be placed on prescribed cluster lines. -/
abbrev Ext (r : ℕ) := Line ⊕ EvenSlot r × Fin (m₀ r)
def Ext.right {r} : Ext r → Right r
  | .inl l => .line l
  | .inr (e,j) => .fan e j

def Ext.line {r} : Ext r → MLine
  | .inl l => .plain l
  | .inr (e,_) => guardLine e.1

def mrel (p : Bundle) (j : MLine) : Prop :=
  (∃ l, j = .plain l ∧
    ((∃ i, p = .inl i ∧ rowInc i l = true) ∨ (p = .inr .w ∧ hasW l = true))) ∨
  ∃ g : Guard, j = guardLine g ∧ (p = .inl (rowOf g) ∨ p = .inr (colOf g))

structure Diagram {I : Type*} (Q : SimpleGraph I) where
  lab : MV ↪ I
  adj : ∀ {p j}, mrel p j → Q.Adj (lab (.inl p)) (lab (.inr j))

end Erdos713.Fan