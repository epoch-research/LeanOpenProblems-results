import Submission.FrontBarrier
import Submission.PinnedBank
import Submission.FrameMenuProvider
import Submission.FoldFinite

/-! # Exclusion of coalescent patterns from the two independent geometric quotas -/
namespace Erdos104.FrontDesign

/-- All incidence, quantitative and algebraic hypotheses, including the use of an
ordinary proper plane frame on the generic component, are furnished by the pattern.
The two premises are the static plane quota and the one function-field obstruction. -/
theorem finite_bound (HQ : AdditiveStatic.StaticQuota ℝ) (field : PocketTest.Law)
    (d : ℕ) (hd : 0<d) : ∃ n₀:ℕ, ∀ {n m:ℕ} (A:Collapse.Pattern n m) (_:Collapse.Populated A),
      n₀≤A.1.val → A.1.val^2≤d*m → ¬Collapse.HasLimit A :=
  excludes (@PinnedBank.verified.{0,0,0,0}) field (FoldQuota.fin HQ) _ _ frames d hd

end Erdos104.FrontDesign
