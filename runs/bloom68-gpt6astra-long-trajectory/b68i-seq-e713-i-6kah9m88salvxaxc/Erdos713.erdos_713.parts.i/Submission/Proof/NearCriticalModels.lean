import Submission.Proof.BoundedCleanNormalForm
import Submission.Proof.ConditionalModelEndpoint

/-! The exact R140 common model proposition, now without a normal-form premise.
No original problem statement or final negation is imported or instantiated. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
namespace F160Bridge

theorem near_critical_models : NearCriticalModels :=
  boundedCleanNormalForm_implies_nearCriticalModels bounded_clean_normal_form

end F160Bridge
