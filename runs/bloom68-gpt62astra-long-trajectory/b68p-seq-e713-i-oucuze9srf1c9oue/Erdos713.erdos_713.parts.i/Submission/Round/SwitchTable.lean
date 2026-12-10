import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

/-!
# Permutation tables with a marked partial Latin board

All rows are total permutations; only the marked cells are certified Latin down
columns. Switch errors are tested on **all** ordered triples, not just on the board.
This interface has no graph dependencies.
-/

namespace Detour713

structure SwitchTable (m : ℕ) where
  row : Fin m → Equiv.Perm (Fin m)
  occupied : Finset (Fin m × Fin m)
  column_inj : ∀ {i j h : Fin m}, (i, h) ∈ occupied → (j, h) ∈ occupied →
    row i h = row j h → i = j

namespace SwitchTable

open Finset

abbrev Triple (m : ℕ) := Fin m × Fin m × Fin m

variable {m : ℕ} (T : SwitchTable m)

def holes : ℕ := m ^ 2 - T.occupied.card

/-- The unique column in row `j` carrying the symbol at `(i,h)`. -/
def mate (i j h : Fin m) : Fin m := (T.row j).symm (T.row i h)

@[simp] theorem row_mate (i j h : Fin m) : T.row j (T.mate i j h) = T.row i h :=
  (T.row j).apply_symm_apply _

@[simp] theorem mate_mate (i j h : Fin m) : T.mate j i (T.mate i j h) = h := by
  simp [mate]

/-- An error compares the two *off-diagonal* symbols. -/
def errors : Finset (Triple m) :=
  univ.filter fun (i, j, h) ↦ T.row j h ≠ T.row i (T.mate i j h)

def error : ℕ := T.errors.card

@[simp] theorem mem_errors {i j h : Fin m} :
    (i, j, h) ∈ T.errors ↔ T.row j h ≠ T.row i (T.mate i j h) := by simp [errors]

/-- Switches with four actual cells, in `Uc,Bv,Bc,Uv` order. -/
def occupiedErrors : Finset (Triple m) := T.errors.filter fun (i, j, h) ↦
  (i, h) ∈ T.occupied ∧ (j, T.mate i j h) ∈ T.occupied ∧
  (j, h) ∈ T.occupied ∧ (i, T.mate i j h) ∈ T.occupied

theorem mem_occupiedErrors {i j h : Fin m} : (i, j, h) ∈ T.occupiedErrors ↔
    T.row j h ≠ T.row i (T.mate i j h) ∧ (i, h) ∈ T.occupied ∧
    (j, T.mate i j h) ∈ T.occupied ∧ (j, h) ∈ T.occupied ∧ (i, T.mate i j h) ∈ T.occupied := by
  simp [occupiedErrors]

end SwitchTable
end Detour713
