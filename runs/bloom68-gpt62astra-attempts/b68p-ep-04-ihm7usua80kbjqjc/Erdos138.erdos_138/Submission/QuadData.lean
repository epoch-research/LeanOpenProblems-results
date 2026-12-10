import Submission.Common

/-! # Input to the two-level radius masks -/
namespace E138

open Finset

noncomputable def idx {Z : Type*} {k : ℕ} (w : Fin k → Z) (z : Z) : Fin (freq w z) ↪o Fin k :=
  (fiber w z).orderEmbOfFin rfl

theorem idx_mem {Z : Type*} {k : ℕ} (w : Fin k → Z) (z : Z) (j : Fin (freq w z)) : w (idx w z j) = z :=
  mem_fiber.mp ((fiber w z).orderEmbOfFin_mem rfl j)

/-- On each repeated row the radii form a quadratic in their local increasing time index;
all repeated rows of a test have the same positive leading coefficient `H`. -/
def QuadRows {Z : Type*} {k R : ℕ} (w : Fin k → Z) (q : Fin k → Fin (R+1)) (H : ℕ) : Prop :=
  ∀ z, 2 ≤ freq w z → ∃ a b : ℤ, ∀ j : Fin (freq w z),
    ((q (idx w z j)).val : ℤ) = (H : ℤ) * (j.val : ℤ)^2 + b * (j.val : ℤ) + a

/-- Residue used as a key in a lookup table. -/
def residue (E ell v : ℕ) : Fin (E+1) := Fin.ofNat _ (v % ell)

def modKey {Z : Type*} {k R : ℕ} (E : ℕ) (ell : Z → ℕ) (w : Fin k → Z)
    (q : Fin k → Fin (R+1)) (t : Fin k) : Z × Fin (E+1) :=
  (w t, residue E (ell (w t)) (q t).val)

def fullKey {Z : Type*} {k R : ℕ} (w : Fin k → Z) (q : Fin k → Fin (R+1)) (t : Fin k) : Z × Fin (R+1) :=
  (w t, q t)

/-- Modular radius keys on a block in the increasing enumeration of one row. -/
noncomputable def blockKeys {Z : Type*} {k R : ℕ} (w : Fin k → Z) (q : Fin k → Fin (R+1))
    (z : Z) (E ell j0 L : ℕ) (hj : j0+L ≤ freq w z) : Finset (Fin (E+1)) :=
  univ.image (fun j : Fin L => residue E ell (q (idx w z ⟨j0+j.val, by omega⟩)).val)

/-- Exact keys on the initial block of one row. -/
noncomputable def longKeys {Z : Type*} [DecidableEq Z] {k R : ℕ} (w : Fin k → Z) (q : Fin k → Fin (R+1))
    (z : Z) (T : ℕ) (h : T ≤ freq w z) : Finset (Z × Fin (R+1)) :=
  univ.image (fun j : Fin T => (z, q (idx w z ⟨j.val, j.isLt.trans_le h⟩)))

end E138
