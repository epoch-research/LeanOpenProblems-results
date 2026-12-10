import Submission.BookLocal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Interfaces for stability of near-sharp square-book bounds -/

open Finset Fintype SimpleGraph
open scoped Classical symmDiff
noncomputable section
namespace MarkStab
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev degR (x : V) : ℝ := G.degree x
abbrev nR (V : Type*) [Fintype V] : ℝ := Fintype.card V
abbrev co (x u : V) : ℝ := Book713.codeg G x u
abbrev cap (L : ℕ) (x y : V) : ℝ := Book713.s G L x y
abbrev dartsum (f : V → V → ℝ) : ℝ := ∑ x, ∑ y ∈ G.neighborFinset x, f x y
abbrev S : ℝ := 2 * (G.edgeFinset.card : ℝ)
abbrev W (L : ℕ) : ℝ := dartsum G (fun x y ↦ degR G x / cap G L x y)

def mass (D : ℝ) (U : Finset V) : ℝ := ∑ x ∈ U, (1 + degR G x / D)

def degloss (D a : ℝ) := mass G D (univ.filter fun x ↦ a < |degR G x/D-1|)
def flagloss (L : ℕ) (d a : ℝ) := dartsum G (fun x y ↦ if a < |cap G L x y / d - 1| then 1 else 0)

/-- A near-optimal input; obtained from a cleaned ordinary book-free graph. -/
structure Input (L : ℕ) (d D e : ℝ) : Prop where
  Npos : 0 < nR V
  Dpos : 0 < D
  dpos : 0 < d
  eqD : D^2 = d * nR V
  edgeLo : (1-e) * nR V * D ≤ S G
  capHi : ∀ x y, G.Adj x y → cap G L x y ≤ 3*d
  capME : dartsum G (cap G L) ≤ (1+e)*d*S G
  costHi : W G L ≤ (1+e)*(nR V)^2

/-- Spotters sharing a heavy pair with a center `y`, available over an actual dart `yx`. -/
def pocket (L : ℕ) (y x : V) : Finset V := insert y (Book713.fatPartners G L y x)

/-- Requirements for a pair `x,u` of neighbors of center `y`. -/
def Nice (L : ℕ) (d a : ℝ) (y x u : V) : Prop :=
    (1-a)*d ≤ co G x u ∧ cap G L y x ≤ (1+a)*d ∧ Book713.common G x u ⊆ pocket G L y x

def nPairs (L : ℕ) (d a : ℝ) (y : V) : ℝ :=
  ((G.neighborFinset y ×ˢ G.neighborFinset y).filter (fun p ↦ ¬Nice G L d a y p.1 p.2)).card

structure NiceCenters (L : ℕ) (d D a b c : ℝ) (T : Finset V) : Prop where
  massBad : mass G D Tᶜ ≤ c*nR V
  regD : ∀ y∈T, |degR G y / D - 1| ≤ a
  almost : ∀ y∈T, nPairs G L d a y ≤ b*(degR G y)^2

/-- Metric ball comparison in the unnormalized symmetric-difference count. -/
abbrev distN (x y : V) : ℝ := @Nat.cast ℝ _ ((G.neighborFinset x ∆ G.neighborFinset y).card)

end MarkStab
