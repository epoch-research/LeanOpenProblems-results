import Submission.Proof.Work.RealCoordRank

/-! # Coordinate rank exchange under a finite tuple tower -/
namespace Erdos1083.RealRank
open Algebra
variable {σ τ K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Exchange the order of a pair of finite tuples in the coordinate tower. -/
theorem exchange_trdeg (x : σ → L) (y : τ → L) :
    trdeg K (PointField K x) + trdeg (PointField K x) (PointField (PointField K x) y) =
      trdeg K (PointField K y) + trdeg (PointField K y) (PointField (PointField K y) x) := by
  let F := PointField K x
  let G := PointField K y
  let A := PointField F y
  let B := PointField G x
  have : FaithfulSMul F A := (faithfulSMul_iff_algebraMap_injective F A).mpr (algebraMap F A).injective
  have : FaithfulSMul G B := (faithfulSMul_iff_algebraMap_injective G B).mpr (algebraMap G B).injective
  rw [trdeg_add_eq K F (A := A),trdeg_add_eq K G (A := B)]
  change trdeg K (A.restrictScalars K) = trdeg K (B.restrictScalars K)
  exact congrArg (fun U : IntermediateField K L ↦ trdeg K U)
    (IntermediateField.adjoin_adjoin_comm K (Set.range x) (Set.range y))

end Erdos1083.RealRank
