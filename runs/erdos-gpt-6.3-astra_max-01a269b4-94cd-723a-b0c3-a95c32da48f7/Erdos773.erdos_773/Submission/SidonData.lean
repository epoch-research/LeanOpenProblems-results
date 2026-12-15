import FormalConjecturesForMathlib.Combinatorics.Basic
import Submission.Basic

/-! # From the finite extremal problem to the analytic scale -/
noncomputable section
namespace E773
open Filter Finset

def maxSquares (n : ℕ) := Finset.maxSidonSubsetCard ((Icc 1 n).image (fun j : ℕ => j ^ 2))

def Saving : Prop := ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (maxSquares n:ℝ) < (n:ℝ) ^ (1 - ε)

def BigSequence : Prop := ∃ (s : Scale) (m : ℕ → ℕ), (∀ᶠ i in U, m i ≤ @N s i) ∧
  ¬ @Tiny s (vn (fun i => maxSquares (m i)) / @nH s)

variable [Scale]

def CounterInput : Prop := ∃ f : Fam, Bdd f ∧ ¬ Tiny (vc (mean f)) ∧
  ∀ W : Weights, vc (L W f f f f) = 0

end E773
