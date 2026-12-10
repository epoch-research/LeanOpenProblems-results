import Submission.Proof.MomentTowerKernel
import Submission.Proof.EdgeDescent

/-! # A centered model and a buffered stop rule

The upper prime cut is below the square by half a log-window. Thus division
at a first hit does not clip the child's odd prime window. We stop as soon
as recursing would violate this buffer. This includes a strip just on the
interior side of the usual `v = 2` boundary.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real Parity Tower
noncomputable section

/-- Positive integer endpoint for the centered window (the factor before `T`
remains fixed along the tree). -/
def supportEnd (j : ℕ) (h T : ℝ) : ℕ := ⌊exp (radius j h)*T⌋₊

def rowMass (j : ℕ) (σ h T : ℝ) (P : Finset ℕ) (d : ℕ) : ℝ :=
  ∑ n ∈ Model.sites P d (supportEnd j h T), rowWeight j σ h 0 T n

def sifted (j : ℕ) (σ h T : ℝ) (P : Finset ℕ) : ℝ := rowMass j σ h T P 1

def gap (j : ℕ) (σ h T : ℝ) (P : Finset ℕ) (d : ℕ) (a : ℤ) (m : ℕ) : ℝ :=
  ((liv P d a m).card : ℝ) - sifted j σ h T P

/-- `2 * log z + H ≤ log T` at the current cut `z = T^(1/s)`. -/
def buffered (T s H : ℝ) : Prop := 2 * (1/s*log T) + H ≤ log T

/-- Stop on entry to a child whose strict next sieve does not have room
for another complete odd window after a further prime division. -/
def lastRows (T V s H : ℝ) : Finset ℕ :=
  (edgeChildren T V s).filter fun p => log T < 3*log p + H

/-- The part of the last rows that can have a nonzero even reference, or
can be short of the square prefix needed for the ordinary upper cap. -/
def stripRows (T V s H : ℝ) : Finset ℕ :=
  (lastRows T V s H).filter fun p => 3*log p ≤ log T + H

/-- Discrete support inside the natural-number interval in `rowMass`. -/
theorem upTo_eq {T : ℝ} (hT : 0 < T) (j : ℕ) (h : ℝ) :
    Parity.upTo (log T+radius j h) = Ioc 0 (supportEnd j h T) := by
  unfold Parity.upTo supportEnd
  rw [exp_add, exp_log hT, mul_comm]

end
end Erdos970.Research.Brun.Edge.Buffer
