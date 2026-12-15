import Mathlib

/-!
# Parity of least residues determines their natural order

A fixed predicate for parity on `0, ..., p-1` would also define their
natural order using only field subtraction and Boolean operations.  This is
an elementary finite lemma; the separate non-definability conclusion uses an
external finite-field counting theorem and is not assumed here.

`Submission/Spec.lean` is not changed by this file.
-/

namespace Erdos478Definability

/-- Least-residue subtraction can be recovered from `(x + p - y) % p`. -/
def leastSub (p x y : ℕ) : ℕ := (x + p - y) % p

/-- For odd `p`, the XOR of the parities of `x`, `y` and their least-residue
    difference is exactly the carry bit for `x < y`. -/
theorem leastSub_parity_detects_order (p x y : ℕ)
    (hp : p % 2 = 1) (hx : x < p) (hy : y < p) :
    (leastSub p x y % 2 + x % 2 + y % 2) % 2 = 1 ↔ x < y := by
  by_cases h : x < y
  · have hrlt : x + p - y < p := by omega
    have hr : leastSub p x y = x + p - y := by
      simp [leastSub, Nat.mod_eq_of_lt hrlt]
    rw [hr]
    omega
  · have hsub : x + p - y = (x - y) + p := by omega
    have hsmall : x - y < p := by omega
    have hr : leastSub p x y = x - y := by
      simp [leastSub, hsub, Nat.mod_eq_of_lt hsmall]
    rw [hr]
    omega

end Erdos478Definability
