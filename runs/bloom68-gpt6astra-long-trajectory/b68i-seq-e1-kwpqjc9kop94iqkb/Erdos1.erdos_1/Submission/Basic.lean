import Submission.Helpers

/-! Shared definitions for parity blocks, normalized indices, and independent rows. -/

open scoped BigOperators

namespace Erdos1Disproof

/-- The index normalized by the size of a binary cube. -/
noncomputable def latticeDensity {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) : ℝ :=
  (P.index : ℝ) / (2 : ℝ) ^ d

/-- A short nonzero vector has total charge at least two in absolute value. -/
def HasChargeGap {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) : Prop :=
  ∀ v ∈ P, Ternary v → v ≠ 0 → 2 ≤ |∑ i, v i|

/-- A finite-index block with a faithful ternary height and doubled total charge. -/
structure ParityBlock (d : ℕ) where
  lattice : AddSubgroup (Fin d → ℤ)
  finiteIndex : lattice.FiniteIndex
  height : lattice →+ ℤ
  height_surjective : Function.Surjective height
  charge_eq : ∀ u : lattice, (∑ i, (u : Fin d → ℤ) i) = 2 * height u
  short_height : ∀ u : lattice, Ternary (u : Fin d → ℤ) →
    |height u| ≤ 1 ∧ (height u = 0 → (u : Fin d → ℤ) = 0)

/-- An indexed integer row has no nonzero ternary relation. -/
def IndependentRow {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ c : Fin n → ℤ, Ternary c → (∑ i, c i * a i) = 0 → c = 0

end Erdos1Disproof
