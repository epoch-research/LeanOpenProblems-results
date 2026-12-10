import Submission.Proof.CriticalTransfer

/-! # A taper for testing full coverage

The conducting sets of primes used for a test need not themselves be the
labels of the proposed cover. If the interval really is covered, its full
quadratic energy must be paid for at the actual prime rows, at which the
weights contract by a first difference.
-/

namespace Erdos970.Research.Brun.Sharp.Taper
open Finset
noncomputable section

def tap (Q : ℕ) (A : Finset ℕ) : ℝ := max 0 (Real.log Q - Real.log (denom A))

def norm (Q : ℕ) : ℝ := ∑ A ∈ family (Nat.primesLE Q) Q, wt A * (tap Q A)^2

def hitNorm (Q p : ℕ) : ℝ := ∑ A ∈ family (Nat.primesLE Q) Q,
  wt A * (min (Real.log p) (tap Q A))^2

def basis (A : Finset ℕ) (x : ℤ) : ℝ := ∏ p ∈ A, if p ∣ x.natAbs then 1-(p:ℝ) else 1

def poly (s : Finset ℕ) (Q : ℕ) (f : Finset ℕ → ℝ) (x : ℤ) : ℝ :=
  ∑ A ∈ family s Q, wt A * f A * basis A x

end
end Erdos970.Research.Brun.Sharp.Taper
