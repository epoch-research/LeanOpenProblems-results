import Submission.Supply
import Submission.Blocks
/-! Parity of the prime blocks, and conditions for their placement on the logarithmic scale. -/
noncomputable section
namespace E821
open Finset Real

def Stocks (d : ℕ) : Prop := 1 ≤ d ∧ ∀ i : ℕ, d ≤ i →
    (1:ℝ)/(d * i) ≤ ∑ p ∈ lot 4 i, (p:ℝ)⁻¹ ∧
    (∑ p ∈ lot 4 i, (p:ℝ)⁻¹) ≤ (d:ℝ) / i

def fieldLots (m n c : ℕ) := ((Ico m n).filter fun i => i%2 = c).biUnion (lot 4)

def labelSet (k : ℕ) := fieldLots (k^20) (k^21) 1

def baseLot (d D : ℕ) := log (1+1/(2*(D:ℝ)))/(4*d)

/-- Logarithmic positions grow by a fixed (small) proportion. -/
def place (A D : ℕ) : ℕ → ℕ
  | 0 => 1100*A
  | i+1 => place A D i + place A D i / D

def botSum (A D m : ℕ) := ∑ i ∈ range m, 4*place A D i

def topSum (A D m : ℕ) := ∑ i ∈ range m, 4*place A D (i+1)

/-- `A = log₂ K, E = log₂ X`, `D = 1000*r`. -/
structure Layout (A E D r m : ℕ) : Prop where
  cover : ∀ i < m, 4*place A D (i+1) ≤ 8000*A + botSum A D i
  big : E ≤ botSum A D m * 2
  size : E*(r-1) ≤ botSum A D m * r
  small : ∀ j < m, 4*place A D (j+1) * r ≤ E
  room : topSum A D m + (E/(10000*r))*20 ≤ E
end E821
