import Submission.PtBase
import Submission.AvZero

/-! # Localizing the dilation to a prescribed interval -/

open Finset Real Filter
noncomputable section
namespace Erdos5.Av

def times (M T : ℕ) := Ioc (M*T) ((M+1)*T)

def intGain {k : ℕ} (V X : ℕ) (W : ℕ → ℕ) (M T : ℕ) (j : Fin k) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ (Ioc V X).filter Nat.Prime, log m * ((∑ t ∈ times M T, f (m-W j.val*t) t) / T)

def Found (k Y X M T : ℕ) (W : ℕ → ℕ) :=
  ∃ t ∈ times M T, ∃ n : ℕ, ∃ i j : Fin k, i ≠ j ∧ Y < n + W i.val*t ∧ n + W i.val*t ≤ X ∧
    Consecutive (n + W i.val*t) (n + W j.val*t)

end Erdos5.Av
