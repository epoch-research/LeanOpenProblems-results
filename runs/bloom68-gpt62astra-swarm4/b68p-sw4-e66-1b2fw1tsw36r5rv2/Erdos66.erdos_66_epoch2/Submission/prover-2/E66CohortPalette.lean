import Submission.E66Parabola
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Arithmetic interface for a frozen color of the **normalized** coordinate. The
unconditional f63 implementation is in `E66CohortBranch`. This file has no prime
supply, clock, or assumptions about a host. -/
set_option autoImplicit false
noncomputable section
namespace E66Cohort
open Finset Filter

variable {m p k : ℕ}

/-- At a fixed ordered slope pair, one endpoint fails to distinguish two actual
roots. For `right=true` the endpoint sees the companion `X-x`, with denominator B. -/
def Collision [Fact p.Prime] (right : Bool) (col : ZMod p → Fin k)
    (A B X Y : ZMod p) : Prop :=
  ∃ x ∈ E66Parabola.fiber A B X Y, ∃ y ∈ E66Parabola.fiber A B X Y, x ≠ y ∧
    (if right then col ((X-x)/B) = col ((X-y)/B) else col (x/A) = col (y/A))

/-- A single list of signed roots and a single normalized field coloring. The
exception bound is per endpoint, for each *fixed* field sum and carry pose. -/
structure Palette (a : Fin m → ℕ) (σ : Fin m → ℤ) (exp L p : ℕ) [Fact p.Prime] where
  k : ℕ
  col : ZMod p → Fin k
  root : Fin m → ZMod p
  root_sq : ∀ i, root i ≠ 0 ∧ root i ^ 2 = (σ i : ZMod p) * (a i : ZMod p)
  size : k ^ exp ≤ L * p
  bad : ∀ (right : Bool) (h X Y : ZMod p),
    (by classical exact ((univ.filter (fun ij : Fin m × Fin m =>
      (a ij.1 : ZMod p) + (a ij.2 : ZMod p) = h)).filter (fun ij =>
      Collision right col (a ij.1) (a ij.2) X Y)).card) ≤ 2*((2*exp).sqrt+1)-1

  /-- These are the roots for *this* coloring; not a second, unrelated
  choice of square roots after the separator has been constructed. -/
  ratios : ∀ (c z : ZMod p), z ≠ 0 → ∀ S : Finset (Fin m × Fin m),
    Set.InjOn (fun ij : Fin m × Fin m => root ij.2 / root ij.1) S →
    (by classical exact (S.filter (fun ij => col (c + (root ij.2 / root ij.1) * z) =
      col (c - (root ij.2 / root ij.1) * z))).card) ≤ 2*((2*exp).sqrt+1)-1

/-- Only the finite separator theorem; instantiated by `E66Cohort.branchAPI` from
the signed-root retaining form of `PrimeColor.exists_prime_branch_separator_exp`. No bounds involving physical
widths, grid offsets, residue classes, or lifetimes are assumed in this interface. -/
def BranchAPI : Prop := ∀ {m : ℕ} (a ℓ : Fin m → ℕ) (σ : Fin m → ℤ),
    (∀ i, (ℓ i).Prime) → (∀ i, (a i).factorization (ℓ i) = 1) →
    (∀ {i j}, i ≠ j → ¬ ℓ i ∣ a j) → (∀ i, σ i = 1 ∨ σ i = -1) → ∀ exp : ℕ,
    ∃ L : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p % 4 = 3 →
      (∀ i, legendreSym p (a i) = σ i) → Nonempty (Palette a σ exp L p)

end E66Cohort
