import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # The two six-slot angular words

`A` and `B` are the two open strips in a unit of angle.  A slot is either
its band letter or E.  The tables list all ways to make adjacent letters
different, cyclically.  `CoreEq` compares just the *first* slot in each
repeated pair: its partner is then determined.  The finite checks below
use ordinary kernel reduction.
-/
namespace HNSix.Angular

inductive Mark | P | D | E
  deriving DecidableEq, Repr
inductive Strip | A | B
  deriving DecidableEq, Repr
instance : Fintype Mark := ⟨{.P, .D, .E}, by intro x; cases x <;> decide⟩
instance : Fintype Strip := ⟨{.A, .B}, by intro x; cases x <;> decide⟩

abbrev Slot := Fin 6
abbrev Word := Slot → Mark

namespace Words
open Mark Strip

def band : Strip → Word
  | A => ![P,P,D,P,P,D]
  | B => ![P,D,D,P,D,D]

abbrev Valid (T : Strip) (w : Word) : Prop :=
  (∀ j, w j = band T j ∨ w j = E) ∧ ∀ j, w j ≠ w (j+1)

def table : Strip → Fin 6 → Word
  | A => ![![P,E,D,P,E,D], ![P,E,D,E,P,D], ![P,E,D,E,P,E],
           ![E,P,D,P,E,D], ![E,P,D,E,P,D], ![E,P,E,P,E,D]]
  | B => ![![P,D,E,P,D,E], ![P,D,E,P,E,D], ![P,E,D,P,D,E],
           ![P,E,D,P,E,D], ![P,E,D,E,D,E], ![E,D,E,P,E,D]]

theorem table_valid : ∀ T i, Valid T (table T i) := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem completeVec : ∀ (T : Strip) (a b c d e f : Mark),
    Valid T ![a,b,c,d,e,f] → ∃ k : Fin 6, ∀ j, table T k j = ![a,b,c,d,e,f] j := by
  decide

theorem classify (T : Strip) (w : Word) (h : Valid T w) : ∃ k, table T k = w := by
  have hh : ![w 0,w 1,w 2,w 3,w 4,w 5] = w := by
    funext i; fin_cases i <;> rfl
  obtain ⟨k, hk⟩ := completeVec T (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (hh.symm ▸ h)
  exact ⟨k, (funext hk).trans hh⟩

/-- Antipodal incompatibility is for different non-E letters.
    Adjacencies are checked across words in both directions, but never E/E. -/
abbrev Compatible (v w : Word) : Prop := ∀ j,
  (v j ≠ E → v j ≠ w (j+1)) ∧ (w j ≠ E → w j ≠ v (j+1)) ∧
  (v j = P → w (j+3) ≠ D) ∧ (w j = P → v (j+3) ≠ D)

def shift (w : Word) : Word := fun j => w (j+1)

def first : Strip → Slot | A => 0 | B => 1

abbrev CoreEq (T : Strip) (v w : Word) : Prop :=
  v (first T) = w (first T) ∧ v (first T + 3) = w (first T + 3)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem noTwo : ∀ i j k l : Fin 6,
    CoreEq A (table A i) (table A j) → CoreEq B (table B k) (table B l) →
    Compatible (table A j) (table B k) → Compatible (table B l) (shift (table A i)) → False := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem noOne : ∀ (T : Strip) (i j : Fin 6),
    CoreEq T (table T i) (table T j) → Compatible (table T j) (shift (table T i)) → False := by
  decide

/-- In a repeated pair exactly one slot has the band letter. -/
def primary : Strip → Mark | A => P | B => D

set_option maxRecDepth 16384 in
theorem repeated : ∀ (T : Strip) (i : Fin 6) (j : Slot),
    j = first T ∨ j = first T + 3 →
    (table T i j = primary T ∧ table T i (j+1) = E) ∨
    (table T i j = E ∧ table T i (j+1) = primary T) := by
  decide

end Words
end HNSix.Angular
