import Submission.Stationary17

/-! # Rank-grid bit dictionary and shift laws -/

namespace Erdos104.Stationary

abbrev Role := Fin 3
abbrev Slot := Grid × Role

/-- The same bit dictionary works independently of the finite square size. `d` is a
signed displacement in the original integer plane, *not* a residue class. -/
inductive Key
| mark
| same (i : Role) (d : Grid) (j : Role)
| next (i : Role) (d : Grid) (j : Role)
deriving Encodable, DecidableEq

abbrev Code := Conf Key

def Marked (x : Code) (u : Grid) : Prop := x u .mark = true
def Active (x : Code) (a : Slot) : Prop := Marked x a.1
def Same (x : Code) (a b : Slot) : Prop := x a.1 (.same a.2 (b.1-a.1) b.2) = true
def Next (x : Code) (a b : Slot) : Prop := x a.1 (.next a.2 (b.1-a.1) b.2) = true

def move (t : Grid) (a : Slot) : Slot := (a.1+t, a.2)

@[simp] lemma marked_shift (t u : Grid) (x : Code) : Marked (shift t x) u ↔ Marked x (u+t) := Iff.rfl
@[simp] lemma active_shift (t : Grid) (a : Slot) (x : Code) : Active (shift t x) a ↔ Active x (move t a) := Iff.rfl
@[simp] lemma same_shift (t : Grid) (a b : Slot) (x : Code) : Same (shift t x) a b ↔ Same x (move t a) (move t b) := by simp [Same,shift,move]
@[simp] lemma next_shift (t : Grid) (a b : Slot) (x : Code) : Next (shift t x) a b ↔ Next x (move t a) (move t b) := by simp [Next,shift,move]

end Erdos104.Stationary
