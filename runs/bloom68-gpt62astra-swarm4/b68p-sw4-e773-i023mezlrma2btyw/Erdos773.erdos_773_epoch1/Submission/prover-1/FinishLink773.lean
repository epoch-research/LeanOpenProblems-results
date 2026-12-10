import Submission.ShellInverseEndpoint773

/-! # The square-Sidon disproof from the native atomic matrix estimate -/

namespace FinishLink773
open Filter Scales773 Finish773 LiftKernel773 ChirpDict773Consumer

/-- Fix one ultrafilter over the natural-number tail; no filter is part of the input. -/
noncomputable abbrev shellU : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)

/-- This is the literal `atomic_of_matrix` inequality, needed only on rich shells
and for this one ultrafilter. There is no condition on the lengths of the lists. -/
def MatrixInput : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k → RichShells k → ∀ v : ℕ → PairList,
    Subpow shellU (X k) (fun i => (v i).mass) →
    ∃ e : ℕ → ℝ, Tiny shellU (X k) e ∧ ∀ᶠ i in shellU,
      c * ‖(v i).mean (N (k i))‖^2 - e i ≤ ((v i).matrix (k i)).re

/-- The sole premise is a lower bound on the original, truncated chirp matrices. -/
theorem not_nearFull_of_matrix (pos : MatrixInput) : ¬ NearFull m := by
  have hU : (shellU : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  apply Finish773.not_nearFull_of_primeShell shellU hU
  intro k hk hr
  have hN := tendsto_shellN (hk.tendsto_atTop.mono_left hU)
  exact LiftKernel773.hasCountEstimate hU hk hr (fun i => ChirpDict773.dict (N (k i)))
    (ShellInverse773.sequentialMixedInv hU hk hr)
    (ChirpDict773Consumer.atomic_of_matrix hN (pos k hk hr))

end FinishLink773
