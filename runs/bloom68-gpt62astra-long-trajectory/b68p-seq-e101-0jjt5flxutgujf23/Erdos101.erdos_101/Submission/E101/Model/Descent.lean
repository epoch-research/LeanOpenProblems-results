import Submission.E101.Model.DescentStep

/-! # The algebraic-period handoff from a dense failure

A bound on the dimension of the extendible space modulo polynomial gauges
is well founded even when the ergodic probability space and the mark types
change at each step. At termination algebraicity is tested on closed walks
of the actual output name graph.
-/
namespace E101.Model.Descent
open Process MeasureTheory
noncomputable section

/-- At finite deficit, the gauge captures all restrictions on some active drawing. -/
theorem exists_periodic_state {gap : ℝ} (hg : 0 < gap) (n : ℕ) (s : State gap) (hn : s.Bounded n) :
    ∃ t : State gap, ∀ᵐ z ∂t.law, ∀ V : Valid gap (t.X z), Periods.AlgebraicPeriods (t.X z) V hg := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    obtain rep | ⟨k,lt,t,ht⟩ := step s hg hn
    · exact ⟨s,s.S.algebraicPeriods_of_framesParent hg s.valid s.bits s.mask s.U s.frame rep⟩
    · exact ih k lt t ht

/-- No thinning at this output forgets the joint capped finite redraws. -/
theorem periods_of_denseFailure (bad : DenseFailure) : ∃ gap : ℝ, ∃ hg : 0 < gap,
    ∃ t : State gap, ∀ᵐ z ∂t.law, ∀ V : Valid gap (t.X z), Periods.AlgebraicPeriods (t.X z) V hg := by
  obtain ⟨gap,hg,ν,D⟩ := exists_drawing_of_denseFailure bad
  obtain ⟨s⟩ := exists_state D hg
  exact ⟨gap,hg,exists_periodic_state hg s.r s s.bounded⟩

end
end E101.Model.Descent
