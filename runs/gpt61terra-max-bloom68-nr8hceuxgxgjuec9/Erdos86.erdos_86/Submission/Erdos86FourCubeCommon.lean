import Mathlib
import Mathlib.Tactic.Sat.FromLRAT


/-!
# Boolean data for the Q4 moment inequality

The sixteen vertices and thirty-two edges of Q4 are enumerated explicitly.
`Q4Finite.threshold` is a verified unary cardinality circuit; the truth-table
and square lemmas justify each clause of the certificate encodings.
All small truth tables are reduced by the Lean kernel.
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos86FourCube

namespace Q4Atoms

def degree0 (g : Fin 32 → Bool) : BitVec 3 := (if (g 0) then (1 : BitVec 3) else 0) + (if (g 1) then (1 : BitVec 3) else 0) + (if (g 2) then (1 : BitVec 3) else 0) + (if (g 3) then (1 : BitVec 3) else 0)

def degree1 (g : Fin 32 → Bool) : BitVec 3 := (if (g 0) then (1 : BitVec 3) else 0) + (if (g 4) then (1 : BitVec 3) else 0) + (if (g 5) then (1 : BitVec 3) else 0) + (if (g 6) then (1 : BitVec 3) else 0)

def degree2 (g : Fin 32 → Bool) : BitVec 3 := (if (g 1) then (1 : BitVec 3) else 0) + (if (g 7) then (1 : BitVec 3) else 0) + (if (g 8) then (1 : BitVec 3) else 0) + (if (g 9) then (1 : BitVec 3) else 0)

def degree3 (g : Fin 32 → Bool) : BitVec 3 := (if (g 4) then (1 : BitVec 3) else 0) + (if (g 7) then (1 : BitVec 3) else 0) + (if (g 10) then (1 : BitVec 3) else 0) + (if (g 11) then (1 : BitVec 3) else 0)

def degree4 (g : Fin 32 → Bool) : BitVec 3 := (if (g 2) then (1 : BitVec 3) else 0) + (if (g 12) then (1 : BitVec 3) else 0) + (if (g 13) then (1 : BitVec 3) else 0) + (if (g 14) then (1 : BitVec 3) else 0)

def degree5 (g : Fin 32 → Bool) : BitVec 3 := (if (g 5) then (1 : BitVec 3) else 0) + (if (g 12) then (1 : BitVec 3) else 0) + (if (g 15) then (1 : BitVec 3) else 0) + (if (g 16) then (1 : BitVec 3) else 0)

def degree6 (g : Fin 32 → Bool) : BitVec 3 := (if (g 8) then (1 : BitVec 3) else 0) + (if (g 13) then (1 : BitVec 3) else 0) + (if (g 17) then (1 : BitVec 3) else 0) + (if (g 18) then (1 : BitVec 3) else 0)

def degree7 (g : Fin 32 → Bool) : BitVec 3 := (if (g 10) then (1 : BitVec 3) else 0) + (if (g 15) then (1 : BitVec 3) else 0) + (if (g 17) then (1 : BitVec 3) else 0) + (if (g 19) then (1 : BitVec 3) else 0)

def degree8 (g : Fin 32 → Bool) : BitVec 3 := (if (g 3) then (1 : BitVec 3) else 0) + (if (g 20) then (1 : BitVec 3) else 0) + (if (g 21) then (1 : BitVec 3) else 0) + (if (g 22) then (1 : BitVec 3) else 0)

def degree9 (g : Fin 32 → Bool) : BitVec 3 := (if (g 6) then (1 : BitVec 3) else 0) + (if (g 20) then (1 : BitVec 3) else 0) + (if (g 23) then (1 : BitVec 3) else 0) + (if (g 24) then (1 : BitVec 3) else 0)

def degree10 (g : Fin 32 → Bool) : BitVec 3 := (if (g 9) then (1 : BitVec 3) else 0) + (if (g 21) then (1 : BitVec 3) else 0) + (if (g 25) then (1 : BitVec 3) else 0) + (if (g 26) then (1 : BitVec 3) else 0)

def degree11 (g : Fin 32 → Bool) : BitVec 3 := (if (g 11) then (1 : BitVec 3) else 0) + (if (g 23) then (1 : BitVec 3) else 0) + (if (g 25) then (1 : BitVec 3) else 0) + (if (g 27) then (1 : BitVec 3) else 0)

def degree12 (g : Fin 32 → Bool) : BitVec 3 := (if (g 14) then (1 : BitVec 3) else 0) + (if (g 22) then (1 : BitVec 3) else 0) + (if (g 28) then (1 : BitVec 3) else 0) + (if (g 29) then (1 : BitVec 3) else 0)

def degree13 (g : Fin 32 → Bool) : BitVec 3 := (if (g 16) then (1 : BitVec 3) else 0) + (if (g 24) then (1 : BitVec 3) else 0) + (if (g 28) then (1 : BitVec 3) else 0) + (if (g 30) then (1 : BitVec 3) else 0)

def degree14 (g : Fin 32 → Bool) : BitVec 3 := (if (g 18) then (1 : BitVec 3) else 0) + (if (g 26) then (1 : BitVec 3) else 0) + (if (g 29) then (1 : BitVec 3) else 0) + (if (g 31) then (1 : BitVec 3) else 0)

def degree15 (g : Fin 32 → Bool) : BitVec 3 := (if (g 19) then (1 : BitVec 3) else 0) + (if (g 27) then (1 : BitVec 3) else 0) + (if (g 30) then (1 : BitVec 3) else 0) + (if (g 31) then (1 : BitVec 3) else 0)

def lows (g : Fin 32 → Bool) : BitVec 6 :=
  (if ((degree0 g) == (1 : BitVec 3)) || ((degree0 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree1 g) == (1 : BitVec 3)) || ((degree1 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree2 g) == (1 : BitVec 3)) || ((degree2 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree3 g) == (1 : BitVec 3)) || ((degree3 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree4 g) == (1 : BitVec 3)) || ((degree4 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree5 g) == (1 : BitVec 3)) || ((degree5 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree6 g) == (1 : BitVec 3)) || ((degree6 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree7 g) == (1 : BitVec 3)) || ((degree7 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree8 g) == (1 : BitVec 3)) || ((degree8 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree9 g) == (1 : BitVec 3)) || ((degree9 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree10 g) == (1 : BitVec 3)) || ((degree10 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree11 g) == (1 : BitVec 3)) || ((degree11 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree12 g) == (1 : BitVec 3)) || ((degree12 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree13 g) == (1 : BitVec 3)) || ((degree13 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree14 g) == (1 : BitVec 3)) || ((degree14 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree15 g) == (1 : BitVec 3)) || ((degree15 g) == (2 : BitVec 3)) then (1 : BitVec 6) else 0)

def centers (g : Fin 32 → Bool) : BitVec 6 :=
  (if ((degree0 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree1 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree2 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree3 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree4 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree5 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree6 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree7 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree8 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree9 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree10 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree11 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree12 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree13 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree14 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0) +
  (if ((degree15 g) == (4 : BitVec 3)) then (1 : BitVec 6) else 0)

def squarefree (g : Fin 32 → Bool) : Bool :=
  !((g 0) && (g 4) && (g 7) && (g 1)) &&
  !((g 0) && (g 5) && (g 12) && (g 2)) &&
  !((g 0) && (g 6) && (g 20) && (g 3)) &&
  !((g 1) && (g 8) && (g 13) && (g 2)) &&
  !((g 1) && (g 9) && (g 21) && (g 3)) &&
  !((g 2) && (g 14) && (g 22) && (g 3)) &&
  !((g 4) && (g 10) && (g 15) && (g 5)) &&
  !((g 4) && (g 11) && (g 23) && (g 6)) &&
  !((g 5) && (g 16) && (g 24) && (g 6)) &&
  !((g 7) && (g 10) && (g 17) && (g 8)) &&
  !((g 7) && (g 11) && (g 25) && (g 9)) &&
  !((g 8) && (g 18) && (g 26) && (g 9)) &&
  !((g 10) && (g 19) && (g 27) && (g 11)) &&
  !((g 12) && (g 15) && (g 17) && (g 13)) &&
  !((g 12) && (g 16) && (g 28) && (g 14)) &&
  !((g 13) && (g 18) && (g 29) && (g 14)) &&
  !((g 15) && (g 19) && (g 30) && (g 16)) &&
  !((g 17) && (g 19) && (g 31) && (g 18)) &&
  !((g 20) && (g 23) && (g 25) && (g 21)) &&
  !((g 20) && (g 24) && (g 28) && (g 22)) &&
  !((g 21) && (g 26) && (g 29) && (g 22)) &&
  !((g 23) && (g 27) && (g 30) && (g 24)) &&
  !((g 25) && (g 27) && (g 31) && (g 26)) &&
  !((g 28) && (g 30) && (g 31) && (g 29))

end Q4Atoms

def bdeg (e : Fin 32 → Bool) : Fin 16 → BitVec 3 :=
  ![Q4Atoms.degree0 e, Q4Atoms.degree1 e, Q4Atoms.degree2 e, Q4Atoms.degree3 e, Q4Atoms.degree4 e, Q4Atoms.degree5 e, Q4Atoms.degree6 e, Q4Atoms.degree7 e, Q4Atoms.degree8 e, Q4Atoms.degree9 e, Q4Atoms.degree10 e, Q4Atoms.degree11 e, Q4Atoms.degree12 e, Q4Atoms.degree13 e, Q4Atoms.degree14 e, Q4Atoms.degree15 e]


namespace Q4Finite
open Sat

def d4 (a b c d : Bool) : BitVec 3 :=
  (if a then 1 else 0) + (if b then 1 else 0) +
    (if c then 1 else 0) + (if d then 1 else 0)
def full (a b c d : Bool) : Bool := d4 a b c d == 4
def low (a b c d : Bool) : Bool := (d4 a b c d == 1) || (d4 a b c d == 2)
def centerB (g : Fin 32 → Bool) (v : Fin 16) : Bool := bdeg g v == 4
def lowB (g : Fin 32 → Bool) (v : Fin 16) : Bool := (bdeg g v == 1) || (bdeg g v == 2)

def centerList (g : Fin 32 → Bool) : List Bool := [
  centerB g 15,
  centerB g 14,
  centerB g 13,
  centerB g 12,
  centerB g 11,
  centerB g 10,
  centerB g 9,
  centerB g 8,
  centerB g 7,
  centerB g 6,
  centerB g 5,
  centerB g 4,
  centerB g 3,
  centerB g 2,
  centerB g 1,
  centerB g 0]
def lowList (g : Fin 32 → Bool) : List Bool := [
  lowB g 15,
  lowB g 14,
  lowB g 13,
  lowB g 12,
  lowB g 11,
  lowB g 10,
  lowB g 9,
  lowB g 8,
  lowB g 7,
  lowB g 6,
  lowB g 5,
  lowB g 4,
  lowB g 3,
  lowB g 2,
  lowB g 1,
  lowB g 0]

/-- Unary cardinality circuit, written as a Boolean expression. -/
def threshold : Nat → List Bool → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, b :: bs => threshold (k+1) bs || (b && threshold k bs)

def numTrue : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + numTrue bs

theorem threshold_correct (k : Nat) (bs : List Bool) :
    threshold k bs = true ↔ k ≤ numTrue bs := by
  induction bs generalizing k with
  | nil => cases k <;> simp [threshold, numTrue]
  | cons b bs ih =>
    cases k with
    | zero => simp [threshold]
    | succ k =>
      simp only [threshold, Bool.or_eq_true, Bool.and_eq_true, ih]
      cases b <;> simp [numTrue] <;> omega

theorem satAnd (v : Sat.Valuation) {f g : Sat.Fmla}
    (h1 : v.satisfies_fmla f) (h2 : v.satisfies_fmla g) :
    v.satisfies_fmla (Sat.Fmla.and f g) := by
  constructor
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact h1.prop c h
  · exact h2.prop c h

theorem satOne (v : Sat.Valuation) {c : Sat.Clause} (h : v.satisfies c) :
    v.satisfies_fmla (Sat.Fmla.one c) := by
  constructor
  intro d hd
  have : d = c := by simpa [Sat.Fmla.one] using hd
  subst d
  exact h

theorem full0 : ∀ a b c d : Bool, full a b c d = true → ¬ (a = true) → False := by decide
theorem full1 : ∀ a b c d : Bool, full a b c d = true → ¬ (b = true) → False := by decide
theorem full2 : ∀ a b c d : Bool, full a b c d = true → ¬ (c = true) → False := by decide
theorem full3 : ∀ a b c d : Bool, full a b c d = true → ¬ (d = true) → False := by decide
theorem full4 : ∀ a b c d : Bool, ¬ (full a b c d = true) → a = true → b = true → c = true → d = true → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low0 : ∀ a b c d : Bool, ¬ (a = true) → ¬ (b = true) → ¬ (c = true) → ¬ (d = true) → low a b c d = true → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low1 : ∀ a b c d : Bool, a = true → ¬ (b = true) → ¬ (c = true) → ¬ (d = true) → ¬ (low a b c d = true) → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low2 : ∀ a b c d : Bool, ¬ (a = true) → b = true → ¬ (c = true) → ¬ (d = true) → ¬ (low a b c d = true) → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low3 : ∀ a b c d : Bool, a = true → b = true → ¬ (c = true) → ¬ (d = true) → ¬ (low a b c d = true) → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low4 : ∀ a b c d : Bool, ¬ (a = true) → ¬ (b = true) → c = true → ¬ (d = true) → ¬ (low a b c d = true) → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low5 : ∀ a b c d : Bool, a = true → ¬ (b = true) → c = true → ¬ (d = true) → ¬ (low a b c d = true) → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low6 : ∀ a b c d : Bool, ¬ (a = true) → b = true → c = true → ¬ (d = true) → ¬ (low a b c d = true) → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low7 : ∀ a b c d : Bool, a = true → b = true → c = true → ¬ (d = true) → low a b c d = true → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low8 : ∀ a b c d : Bool, ¬ (a = true) → ¬ (b = true) → ¬ (c = true) → d = true → ¬ (low a b c d = true) → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low9 : ∀ a b c d : Bool, a = true → ¬ (b = true) → ¬ (c = true) → d = true → ¬ (low a b c d = true) → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low10 : ∀ a b c d : Bool, ¬ (a = true) → b = true → ¬ (c = true) → d = true → ¬ (low a b c d = true) → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low11 : ∀ a b c d : Bool, a = true → b = true → ¬ (c = true) → d = true → low a b c d = true → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low12 : ∀ a b c d : Bool, ¬ (a = true) → ¬ (b = true) → c = true → d = true → ¬ (low a b c d = true) → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low13 : ∀ a b c d : Bool, a = true → ¬ (b = true) → c = true → d = true → low a b c d = true → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low14 : ∀ a b c d : Bool, ¬ (a = true) → b = true → c = true → d = true → low a b c d = true → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem low15 : ∀ a b c d : Bool, a = true → b = true → c = true → d = true → low a b c d = true → False := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem gate0 : ∀ a b c : Bool, (a || (b && c)) = true → ¬ (a = true) → ¬ (b = true) → False := by decide
theorem gate1 : ∀ a b c : Bool, (a || (b && c)) = true → ¬ (a = true) → ¬ (c = true) → False := by decide
theorem gate2 : ∀ a b c : Bool, a = true → ¬ ((a || (b && c)) = true) → False := by decide
theorem gate3 : ∀ a b c : Bool, b = true → c = true → ¬ ((a || (b && c)) = true) → False := by decide

theorem sq0 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 0 = true ∧ g 4 = true ∧ g 7 = true ∧ g 1 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq1 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 0 = true ∧ g 5 = true ∧ g 12 = true ∧ g 2 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq2 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 0 = true ∧ g 6 = true ∧ g 20 = true ∧ g 3 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq3 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 1 = true ∧ g 8 = true ∧ g 13 = true ∧ g 2 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq4 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 1 = true ∧ g 9 = true ∧ g 21 = true ∧ g 3 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq5 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 2 = true ∧ g 14 = true ∧ g 22 = true ∧ g 3 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq6 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 4 = true ∧ g 10 = true ∧ g 15 = true ∧ g 5 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq7 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 4 = true ∧ g 11 = true ∧ g 23 = true ∧ g 6 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq8 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 5 = true ∧ g 16 = true ∧ g 24 = true ∧ g 6 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq9 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 7 = true ∧ g 10 = true ∧ g 17 = true ∧ g 8 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq10 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 7 = true ∧ g 11 = true ∧ g 25 = true ∧ g 9 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq11 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 8 = true ∧ g 18 = true ∧ g 26 = true ∧ g 9 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq12 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 10 = true ∧ g 19 = true ∧ g 27 = true ∧ g 11 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq13 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 12 = true ∧ g 15 = true ∧ g 17 = true ∧ g 13 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq14 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 12 = true ∧ g 16 = true ∧ g 28 = true ∧ g 14 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq15 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 13 = true ∧ g 18 = true ∧ g 29 = true ∧ g 14 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq16 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 15 = true ∧ g 19 = true ∧ g 30 = true ∧ g 16 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq17 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 17 = true ∧ g 19 = true ∧ g 31 = true ∧ g 18 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq18 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 20 = true ∧ g 23 = true ∧ g 25 = true ∧ g 21 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq19 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 20 = true ∧ g 24 = true ∧ g 28 = true ∧ g 22 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq20 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 21 = true ∧ g 26 = true ∧ g 29 = true ∧ g 22 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq21 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 23 = true ∧ g 27 = true ∧ g 30 = true ∧ g 24 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq22 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 25 = true ∧ g 27 = true ∧ g 31 = true ∧ g 26 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

theorem sq23 (g : Fin 32 → Bool) (h : Q4Atoms.squarefree g = true) : ¬ (g 28 = true ∧ g 30 = true ∧ g 31 = true ∧ g 29 = true) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp [Q4Atoms.squarefree, h1, h2, h3, h4] at h

end Q4Finite

end Erdos86FourCube
