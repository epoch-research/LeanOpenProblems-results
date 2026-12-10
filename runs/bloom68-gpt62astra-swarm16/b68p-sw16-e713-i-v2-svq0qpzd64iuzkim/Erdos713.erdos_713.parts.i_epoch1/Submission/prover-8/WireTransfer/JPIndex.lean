import Submission.WireTransfer.Frame

/-! # Incidence indices and the honest terminal lookup of a projected frame

No ambient line through a pair, or point on a pair of lines, is postulated.
`Lookup` stores just the two *successful* terminal lookups used by the sampler.
-/

namespace Erdos713.WT.JP

variable {P : Type*} {R : P → P → Prop}

/-- Center `none`, marked leaf `some none`, named leaf `some (some i)`. -/
abbrev Slot (n : ℕ) := Option (Option (Fin n))

/-- Ordered triples ABX, CDX, ACY, BDY, ADZ, BCZ. -/
def secIndex (s : Fin 6) : Fin 3 → Fin 7 := ![secA s, secB s, secD s]

theorem sec_flag : ∀ s i, edgeP (secIndex s i) (secLine s) := by decide

/-- Restriction of a common endpoint to a four-track wire. -/
def liftSlot (f : Fin 3 → Fin 7) (k : Slot 3) : Slot 7 := k.map (Option.map f)

/-- A representative occurrence of each frame point in one of the six *true*
inputs. The terminal is not used in constructing the seven true output rays. -/
def pickSec : Fin 7 → Fin 6 := ![0, 0, 1, 1, 0, 2, 4]

def pickLeaf : Fin 7 → Fin 3 := ![0, 1, 0, 1, 2, 2, 2]

@[simp] theorem pick_index : ∀ i, secIndex (pickSec i) (pickLeaf i) = i := by decide

/-- The terminal line `XY` has its third marked point at `UZ ∩ XY`, *not*
necessarily at `Z`. Failed lookups do not give an element of this type. -/
structure Lookup (F : Frame R) (U : P) where
  h : P
  tip : P
  U_h : R U h
  Z_h : R (F.pt 6) h
  tip_h : R tip h
  tip_g : R tip (F.ln 6)

namespace Lookup

variable {F : Frame R} {U : P} (T : Lookup F U)

/-- The three actual free point inputs on the terminal row. -/
def pt : Fin 3 → P := ![F.pt 4, F.pt 5, T.tip]

theorem pt_inc (i : Fin 3) : R (T.pt i) (F.ln 6) := by
  fin_cases i
  · exact F.inc 4 6 (by decide)
  · exact F.inc 5 6 (by decide)
  · exact T.tip_g

theorem pt_eq_of_ne {i : Fin 3} (hi : i ≠ 2) : T.pt i = F.pt (diag i) := by
  fin_cases i <;> first | rfl | exact (hi rfl).elim

theorem tip_ne_Z [Fintype P] {q : ℕ} (G : Plane P q) (F : Frame G.I)
    {U : P} (T : Lookup F U) : T.tip ≠ F.pt 6 := by
  intro h
  exact G.false_terminal F (h ▸ T.tip_g)

end Lookup

end Erdos713.WT.JP
