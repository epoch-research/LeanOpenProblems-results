import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# Kernel-checked modular arithmetic for the 13th-power local obstruction

This finite arithmetic certificate checks the specific three character values
used to reject the mixed `R(23,1)` profile at 131.  It does not formalize
local fields, the universal row classification, Dirichlet, or the finite
meet-in-the-middle searches.  The file does not import or modify `Spec.lean`.
-/

namespace Erdos672PeriodicWitness

def char131 (x : ℕ) : ℕ := x ^ 10 % 131

def compatible131 (t : Fin 131) : Bool :=
  let u := char131 (t.val + 2)
  let v := char131 (t.val + 23)
  let w := char131 (t.val + 24)
  (u == 0 || v == 0 || (107 * v) % 131 == u) &&
  (u == 0 || w == 0 || (107 * w) % 131 == (99 * u) % 131) &&
  (v == 0 || w == 0 || w == (99 * v) % 131)

/-- Even when one of the three branch indices is omitted, no finite residue
satisfies all pairwise 13th-character equations. -/
theorem no_compatible_finite_residue :
    ∀ t : Fin 131, compatible131 t = false := by
  decide

/-- At projective infinity the first two required characters differ. -/
theorem no_compatible_infinity : (107 : ℕ) ≠ 1 := by decide

theorem displayed_character_values :
    2 ^ 10 % 131 = 107 ∧ 552 ^ 10 % 131 = 99 ∧
    23 ^ 10 % 131 = 112 ∧ 23 ^ 12 % 169 = 1 ∧
    23 ^ 4 % 53 = 1 ∧ 23 ^ 6 % 79 = 1 := by
  norm_num

end Erdos672PeriodicWitness
