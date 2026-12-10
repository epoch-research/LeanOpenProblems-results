import Submission.Replica17.Measure.ColorCovBridge23
import Submission.Replica17.Measure.Greedy3
import Submission.Replica17.Measure.TwoSteps
import Submission.Replica17.Measure.USC4
import Submission.Replica17.Measure.MeasureJoin29

/-!
# Measurable independent masks give a dense-open proper five-coloring

This is the measurable-to-open middle step. All virtual density assertions and zero-mask
identities are consequences, not additional assumptions.
-/
open MeasureTheory Set Function Measure24

namespace Reg29

/-- Five Borel independent masks covering a.e. imply five disjoint independent open sets
covering densely. -/
theorem open_of_measurable (hm : ColorCov23.HasConullMasks (Fin 5)) :
    ∃ O : Fin 5 → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧ Pairwise (Disjoint on O) ∧
      ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1 := by
  rcases hm with ⟨A, hmA, hcover, hiA⟩
  choose M hAM hM hiM _ hzM using fun i =>
    exists_maximal_zero_mask (hmA i) (aeIndependent_of_independent (hiA i))
  apply regular_of_enlargements A hcover hiA M hM
    (fun i => Filter.Eventually.of_forall fun x hx => hAM i hx) hiM
  intro i
  obtain ⟨h,hu,he⟩ := USC4.parametrized σ α continuous_α.measurable (hM i)
    (tendsto_twoStep_indicator (hM i)) ((hzM i).mono fun x hx => iff_of_eq hx)
  exact ⟨h,hu,he.symm⟩

end Reg29
