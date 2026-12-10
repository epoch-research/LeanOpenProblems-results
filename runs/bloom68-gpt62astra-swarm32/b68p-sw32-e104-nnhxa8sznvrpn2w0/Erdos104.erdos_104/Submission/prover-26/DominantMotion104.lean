import Submission.AtScalar104
import Submission.RealMotion104

/-! # A mixed square class determines a common motion on dominant real pairs -/

namespace Erdos104.DominantMotion

open scoped TensorProduct

universe u

/-- If all four split-coordinate points are individually dominant and paired by
coefficient-compatible conjugations, equality of the mixed square classes
forces one motion over `k` to take both points to their primed counterparts. -/
theorem motion_of_square {k F G K : Type u} [Field k] [Field F] [Field G] [Field K]
    [Algebra k F] [Algebra k G] [CharZero k] [IsAlgClosed k] [FinTrdeg k F]
    [Algebra (F ⊗[k] G) K] [IsFractionRing (F ⊗[k] G) K]
    {x x' : F × F} {y y' : G × G}
    (σ : k →+* k) (σF : F →+* F) (σG : G →+* G)
    (cF : ∀ a, σF (algebraMap k F a) = algebraMap k F (σ a))
    (cG : ∀ a, σG (algebraMap k G a) = algebraMap k G (σ a))
    (hp : RealMotion.Paired σF x) (hp' : RealMotion.Paired σF x')
    (hq : RealMotion.Paired σG y) (hq' : RealMotion.Paired σG y')
    (hx : AlgebraicIndependent k ![x.1, x.2]) (hx' : AlgebraicIndependent k ![x'.1, x'.2])
    (hy : AlgebraicIndependent k ![y.1, y.2]) (hy' : AlgebraicIndependent k ![y'.1, y'.2])
    (h : IsSquare (algebraMap (F ⊗[k] G) K (MixedTaylor.tensorDisc x y) /
      algebraMap (F ⊗[k] G) K (MixedTaylor.tensorDisc x' y'))) :
    ∃ M : SplitMotion.Motion k, x' = M.act x ∧ y' = M.act y := by
  have hx₁ : Transcendental k x.1 := hx.transcendental 0
  refine RealMotion.motion_of_scalar_match σ σF σG cF cG hp hp' hq hq' hx₁
    (hx.transcendental 1) hy (hy'.transcendental 0) (hy'.transcendental 1) ?_ h
  simpa only [FiberDescent.atTrans, RatFunc.liftAlgHom_apply, ChordMap.ev] using
    AtScalar.both_dominant hx₁ hy hy' h hx'

end Erdos104.DominantMotion
