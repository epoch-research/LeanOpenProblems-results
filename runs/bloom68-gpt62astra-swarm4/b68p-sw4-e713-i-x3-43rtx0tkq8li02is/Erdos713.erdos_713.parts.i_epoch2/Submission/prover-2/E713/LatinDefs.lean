import FormalConjecturesUtil

/-! Basic notions for the order-rounding step. -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin
noncomputable section

/-- Hamming distance of two permutations, normalized by the underlying cardinal. -/
def dh {X : Type*} [Fintype X] (f g : Equiv.Perm X) : ℝ :=
  ((Finset.univ.filter fun x => f x ≠ g x).card : ℝ) / Fintype.card X

/-- Off-diagonal ordered pairs in a finite type. -/
def off (X : Type*) [Fintype X] : Finset (X × X) := Finset.univ.offDiag

/-- Number of distinct entries attained in column `x` over all rows. -/
def imageCard {R X : Type*} [Fintype R] [Fintype X] (σ : R → Equiv.Perm X) (x : X) : ℕ :=
  (Finset.univ.image (fun r : R => σ r x)).card

/-- The fraction of failed intercalate tests, after fully padding the columns and symbols. -/
def interDef {R X : Type*} [Fintype R] [Fintype X] (σ : R → Equiv.Perm X) : ℝ :=
  (∑ r : R, ∑ s : R, dh (((σ s)⁻¹ * (σ r))^2) 1) / (Fintype.card R : ℝ)^2

/-- An asymptotic binary order gap as a fixed relative window, enough to exclude √2·2^j. -/
def BinWindow (d : ℕ) : Prop := ∃ k : ℕ, (9:ℝ)/10 * d ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ (11:ℝ)/10 * d

end
end E713.Latin
