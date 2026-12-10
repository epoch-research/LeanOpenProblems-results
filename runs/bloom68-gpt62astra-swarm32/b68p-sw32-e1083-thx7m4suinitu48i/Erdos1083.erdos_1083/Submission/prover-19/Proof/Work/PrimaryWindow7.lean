import Submission.Proof.Work.PrimarySite7
import Submission.Proof.RealSupport29

/-! # Literal native regular window and graded affine saturation -/
namespace Erdos1083.PrimarySite7

def regularWindow : Window := fun n D h s ↦ ∃ b : Strat.Block (Fin n) ℝ,
  b.guardedComplexity ≤ D ∧ s ⊆ (b.mapCoeff (RingHom.id ℝ)).regLocus ∧ n-b.k ≤ h

abbrev projected : Saturates := fun _ s t ↦ Strat.Block.ProjGE s t

abbrev PrimaryRule (D d e f L : ℕ) (ε C : ℝ) := Rule regularWindow projected D d e f L ε C

end Erdos1083.PrimarySite7
