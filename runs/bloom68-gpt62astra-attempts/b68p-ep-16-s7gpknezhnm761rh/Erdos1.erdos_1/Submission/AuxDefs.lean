import Mathlib

/-! Definitions for the construction of distinct-subset-sum sets. -/

namespace DSS

open Matrix

def ColSum {ι : Type*} [Fintype ι] (B : Matrix ι ι ℚ) (s : ℚ) : Prop :=
  ∀ j, ∑ i, B i j = s

/-- The image of the integral zero-sum lattice misses the open unit cube off zero. -/
def CutsCube {ι : Type*} [Fintype ι] (B : Matrix ι ι ℚ) : Prop :=
  ∀ z : ι → ℤ, (∑ i, z i) = 0 → (∀ i, |(B *ᵥ (fun j ↦ (z j : ℚ))) i| < 1) → z = 0

/-- Projected version, with the omitted coordinate determined by the sum. -/
def Slab {n : ℕ} (D : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ z : Fin n → ℤ, (∀ i, |(D *ᵥ (fun j ↦ (z j : ℚ))) i| < 1) →
    |∑ i, (D *ᵥ (fun j ↦ (z j : ℚ))) i| < 1 → z = 0

/-- A single block can have one nonintegral input. -/
def BlockTest {κ : Type*} [Fintype κ] (Q : Matrix κ κ ℚ) (pivot : κ) : Prop :=
  ∀ u : κ → ℚ, (∀ i, i ≠ pivot → ∃ k : ℤ, u i = k) → (∀ i, |(Q *ᵥ u) i| < 1) →
    |∑ i, u i| < 1 ∧ ((∑ i, u i) = 0 → u = 0)

def NoShort {ι : Type*} [Fintype ι] (a : ι → ℤ) (q : ℕ) : Prop :=
  ∀ z : ι → ℤ, (∑ i, a i * z i) = 0 → (∀ i, |z i| < (q : ℤ)) → z = 0

/-- Adjoin a last row imposing zero column sums. -/
def bal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin (n+1)) (Fin n) ℤ :=
  of fun i j ↦ Fin.snoc (α := fun _ ↦ ℤ) (fun k ↦ A k j) (-(∑ k, A k j)) i

/-- Append a column to get a square matrix. -/
def aug {n : ℕ} {R : Type*} (A : Matrix (Fin (n+1)) (Fin n) R) (v : Fin (n+1) → R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R := of fun i ↦ Fin.snoc (α := fun _ ↦ R) (A i) (v i)

end DSS
