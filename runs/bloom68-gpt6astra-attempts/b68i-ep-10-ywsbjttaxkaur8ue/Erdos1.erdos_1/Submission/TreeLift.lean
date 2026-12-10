import Submission.AuditPacking
import Submission.LiftCoordinates

/-!
# Almost optimal anchored integer families

The integer lift is defined without division in `LiftAlgebra`. The only width
estimate used here is the triangle bound from `LiftNorms`, with the deliberately
padded natural radix `A+3B`. The integer invariant `count_decay` supplies the
finite parameter choice for every positive real error tolerance.

`LiftCoordinates` supplies a self-contained finite-node bridge, so the theorem
does not depend on the availability of any additional node implementation.
-/

namespace Audit4c

/-- Binary cyclic faithfulness becomes the finite-subset anchoring interface. -/
theorem lift_anchored (u : ℕ) :
    SumDistinct.Anchored (LiftCoordinates.weightFn (u+1) (liftL u)) (liftC u) := by
  simpa only [root_liftL] using
    LiftCoordinates.weights_anchored (u+1) (liftL u) (lift_binary_injective u)
      (fun x y h => lift_rank u x y (by simpa only [root_liftL] using h))

end Audit4c

namespace SumDistinct

/-- For every positive error tolerance there is an anchored integer family with
absolute span strictly smaller than a radix at most `(1+ε) 2^n`. -/
theorem smallAnchored_exists (ε : ℝ) (hε : 0 < ε) : SmallAnchored ε := by
  obtain ⟨u,hu⟩ := exists_nat_gt (6/ε)
  refine Audit4c.lift_smallAnchored_of_finite ε (Audit4c.paddedRadix (u+1))
    (Audit4c.LiftCoordinates.weightFn (u+1) (Audit4c.liftL u)) (Audit4c.liftC u)
    (Audit4c.paddedRadix_ge_two (u+1)) (Audit4c.lift_anchored u) ?_ ?_
  · rw [Audit4c.LiftCoordinates.norm_eq]
    simpa only [Audit4c.liftAncNorm, Audit4c.root_liftL, add_comm] using
      Audit4c.lift_ancNorm_padded u
  · have ht : 6/ε ≤ ((u+1 : ℕ) : ℝ)+4 := by push_cast; linarith
    have hb := Audit4c.paddedRadix_real_bound ε hε (u+1) ht
    have hA : (Audit4c.aCount (u+1) : ℝ) =
        (2 : ℝ)^Fintype.card (Audit4c.LiftCoordinates.Node (u+1)) := by
      exact_mod_cast (Audit4c.LiftCoordinates.bits_card_node (u+1)).symm
    simpa only [hA] using hb


end SumDistinct
