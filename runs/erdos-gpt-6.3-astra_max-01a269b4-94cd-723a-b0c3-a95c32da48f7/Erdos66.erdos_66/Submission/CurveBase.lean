import Submission.DesignBase

/-! Parameters for the finite-field construction. -/
namespace Erdos66
open Finset
noncomputable section

variable {k p : ℕ}

def adPairs (k s : ℕ) : Finset (Fin k × Fin k) :=
  univ.filter fun ij ↦ ij.1.val + ij.2.val = s

def Balanced (σ : Fin k → ℤ) (e : ℕ) : Prop := ∀ s : ℕ,
  |∑ ij ∈ adPairs k s, σ ij.1 * σ ij.2| ≤ (e : ℤ)

def shift (t : ℕ) (i : Fin k) : ℤ := (t : ℤ) + 8 * (i.val : ℤ)

def param (p t : ℕ) (i : Fin k) : ZMod p := (shift t i : ZMod p)

open scoped Classical in
def rootBad [Fact p.Prime] (t : ℕ) (c : ZMod p → ℕ) (a b : ZMod p) (k s : ℕ) :
    Finset (Fin k × Fin k) :=
  (adPairs k s).filter fun ij ↦ ∃ v : ZMod p,
    v ^ 2 = param p t ij.2 / param p t ij.1 * b ∧ c (a + v) = c (a - v)

def RootBound [Fact p.Prime] (k t : ℕ) (c : ZMod p → ℕ) (h : ℕ) : Prop :=
  ∀ (a b : ZMod p), b ≠ 0 → ∀ s, #(rootBad t c a b k s) ≤ h

end
end Erdos66
