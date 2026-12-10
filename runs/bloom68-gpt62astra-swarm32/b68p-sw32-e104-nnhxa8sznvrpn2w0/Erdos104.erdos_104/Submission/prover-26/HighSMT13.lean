import Submission.HighArith13
import Submission.SMT21.RichMovingUnit104

/-! # The fixed-pin classifier on a whole finite prefix

Specialize the arithmetic theorem to every index of `Fin m`. The height and its cutoff
remain integers; only the strict bound on the number of exceptional pins is weakened.
-/

namespace Erdos104.HighArith13

open Wronskian

/-- The genuine function-field classifier supplies the finite-prefix interface. -/
theorem field_classifier {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsAlgClosed K] [CharZero K] [CharZero F] (H : TauCeti.IsFunctionField K F) :
    FiniteClassifier (F := F) (height0 H) unitPinThreshold (sharedMatchThreshold 1) := by
  classical
  intro m hm a b ha hb
  obtain ⟨C, hC⟩ := classify_high_fixed_pins H a b ha hb
  refine ⟨C, fun x y hx hxy hsq ↦ ?_⟩
  obtain ⟨o, u, hunit, hoff⟩ := hC x y Finset.univ hx hxy (by simpa using hm)
    (fun i _ ↦ hsq i)
  exact ⟨o, u, hunit, hoff.le⟩

end Erdos104.HighArith13
