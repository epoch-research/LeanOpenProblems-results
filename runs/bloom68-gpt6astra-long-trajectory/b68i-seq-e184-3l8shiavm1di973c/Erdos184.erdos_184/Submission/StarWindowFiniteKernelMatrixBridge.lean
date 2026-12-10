import Submission.StarWindowFiniteKernelProbability
import Submission.StarWindowMatrixAdapted

/-!
# Compatibility with the independently completed matrix owner

Both owners use the SAME `FiniteLaw.Distribution` and `Fin n → Ω` histories.
These equalities identify the separately constructed laws; no existing matrix
source is changed. In particular its finite matrix one-draw results can be
iterated with the scalar owner's support/conditioning/tower API.
-/

noncomputable section
namespace StarWindowFiniteKernel
open FiniteLaw
variable {Ω H : Type*} [Fintype Ω] [Fintype H]

lemma joint_eq_matrix_pair (μ : Distribution H) (K : H → Distribution Ω) :
    joint μ K = StarWindowMatrix.historyPairLaw μ K := by
  apply distribution_ext
  intro p
  rfl

lemma historyLaw_eq_matrix_history (K : (n : ℕ) → History Ω n → Distribution Ω) (n : ℕ) :
    historyLaw K n = StarWindowMatrix.historyLaw K n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [historyLaw, StarWindowMatrix.historyLaw, ih, joint_eq_matrix_pair]

/-- The matrix process's next-draw kernel is its actual positive-history
conditional expectation, as a consequence of the finite construction. -/
lemma matrix_history_conditional_expectation
    (K : (n : ℕ) → History Ω n → Distribution Ω) (n : ℕ) (h : History Ω n)
    (hh : 0 < (StarWindowMatrix.historyLaw K n).weight h) (f : Ω → ℝ) :
    ∃ hp : 0 < (StarWindowMatrix.historyLaw K (n + 1)).prob (fun q => Fin.init q = h),
      (condition (StarWindowMatrix.historyLaw K (n + 1)) (fun q => Fin.init q = h) hp).expectation
        (fun q => f (q (Fin.last n))) = (K n h).expectation f := by
  rw [← historyLaw_eq_matrix_history] at hh ⊢
  refine ⟨by rw [history_prob_init]; exact hh, ?_⟩
  exact history_conditional_expectation K n h hh f

end StarWindowFiniteKernel
