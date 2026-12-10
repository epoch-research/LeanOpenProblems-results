import Submission.FanLiftDefs

/-! # Ordinary quotient labels required for the fan lift -/

namespace Erdos713.Fan

/-- The true lines and the private lines of all guards except `wu`. -/
abbrev MacroLine := Line ⊕ {g : Guard // ¬(rowOf g = .u ∧ colOf g = .w)}

@[simp] theorem card_macroLine : Fintype.card MacroLine = 20 := by decide

namespace Macro

/-- Only `wu` shares a line role, namely the true line `uvw`. -/
def guardLine (g : Guard) : MacroLine :=
  if h : rowOf g = .u ∧ colOf g = .w then .inl .uvw else .inr ⟨g,h⟩

@[simp] theorem guardLine_wu : guardLine ⟨(.u,.w),rfl⟩ = .inl .uvw := rfl

theorem guardLine_private (g : Guard) (h : ¬(rowOf g = .u ∧ colOf g = .w)) :
    guardLine g = .inr ⟨g,h⟩ := dif_neg h

theorem guardLine_injective : Function.Injective guardLine := by decide

/-- All bundle and line roles inject *together* into the undoubled quotient. -/
structure Diagram {I : Type*} (Q : SimpleGraph I) where
  lab : (Bundle ⊕ MacroLine) ↪ I
  row_line (r : Row) (l : Line) : rowInc r l = true →
    Q.Adj (lab (.inl (.inl r))) (lab (.inr (.inl l)))
  w_line (l : Line) : hasW l = true →
    Q.Adj (lab (.inl (.inr .w))) (lab (.inr (.inl l)))
  guard_row (g : Guard) : Q.Adj (lab (.inl (.inl (rowOf g)))) (lab (.inr (guardLine g)))
  guard_col (g : Guard) : Q.Adj (lab (.inl (.inr (colOf g)))) (lab (.inr (guardLine g)))

/-- The line ordering used by the lift and the private-guard sum ordering name
exactly the same 20 roles. -/
private def fromLiftLine : MLine → MacroLine
  | .plain l => .inl l
  | .aux (r,j) => if j = 0 then .inr ⟨⟨(r,.z₁), by cases r <;> rfl⟩, by simp [colOf]⟩
      else .inr ⟨⟨(r,.z₂), by cases r <;> rfl⟩, by simp [colOf]⟩
  | .wb => .inr ⟨⟨(.b,.w), rfl⟩, by decide⟩
  | .wc => .inr ⟨⟨(.c,.w), rfl⟩, by decide⟩

private theorem fromLift_inj : Function.Injective fromLiftLine := by decide

private theorem fromLift_guard : ∀ g, fromLiftLine (Fan.guardLine g) = guardLine g := by decide

/-- Export the sum-indexed diagram directly to the interface of `FanLiftDefs`. -/
def Diagram.toLift {I : Type*} {Q : SimpleGraph I} (D : Diagram Q) : Fan.Diagram Q where
  lab := ((Function.Embedding.refl Bundle).sumMap ⟨fromLiftLine, fromLift_inj⟩).trans D.lab
  adj := by
    rintro p j (⟨l,rfl,⟨r,rfl,hr⟩ | ⟨rfl,hw⟩⟩ | ⟨g,rfl,rfl | rfl⟩)
    · exact D.row_line r l hr
    · exact D.w_line l hw
    · change Q.Adj _ (D.lab (.inr (fromLiftLine (Fan.guardLine g))))
      rw [fromLift_guard]; exact D.guard_row g
    · change Q.Adj _ (D.lab (.inr (fromLiftLine (Fan.guardLine g))))
      rw [fromLift_guard]; exact D.guard_col g

end Macro
end Erdos713.Fan
