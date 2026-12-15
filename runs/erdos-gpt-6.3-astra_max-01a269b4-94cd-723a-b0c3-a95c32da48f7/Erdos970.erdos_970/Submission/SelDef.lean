import Submission.Base
namespace E970
open Real Finset
noncomputable section
/-- sieve mass for a set of squarefree indices -/
def mass (T : Finset ℕ) : ℝ := ∑ d ∈ T, 1/(d.totient:ℝ)
/-- Hit count for a modulus -/
def countMod (x : ℝ) (a : ℤ) (m : ℕ) : ℝ :=
  (((seg x).filter fun n : ℕ ↦ (m:ℤ) ∣ (n:ℤ) - a).card : ℝ)
end
end E970
