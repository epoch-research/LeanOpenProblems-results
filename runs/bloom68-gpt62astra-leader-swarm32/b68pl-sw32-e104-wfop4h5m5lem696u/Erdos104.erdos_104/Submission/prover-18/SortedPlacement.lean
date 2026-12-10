import Submission.SortedWorld
import Submission.CartesianMarks

/-! Physical and labeled field conditions for the actual universal f551 family. -/
namespace Erdos104.SortedWorld
universe u v w t
open Finset
variable {K : ℕ} (T : World.{u,v,w,t} K)

/-- The physical charts of a world and all its actual masks retain precisely the original
ordinary points. There is no relation postulated between the ordinary and residue fields. -/
theorem World.placement (M : Finset T.E) : RealMark.Cartesian M T.row.a T.row.b T.row.c
    (RealMark.pt ∘ T.O.q) (RealMark.pt ∘ T.O.p) (RealMark.pt ∘ T.O.p) (RealMark.pt ∘ T.O.p) :=
  RealGauge.cartesian T.D T.O.p T.O.q T.O.p_inj T.O.q_inj id Function.injective_id T.color
    (fun e _ => T.colors e) (fun e _ => T.O.hit e)

/-- A faithful snapshot of the whole rosters in f627's `Placements` order. -/
theorem placements (K : ℕ) : ∀ T : World.{u,v,w,t} K,
    ∃ (q : T.E → StaticGerms.Pt ℝ) (pa pb pc : T.I → StaticGerms.Pt ℝ),
    RealMark.Cartesian T.fiber.P.E T.fiber.P.a T.fiber.P.b T.fiber.P.c q pa pb pc :=
  fun T => ⟨_,_,_,_,T.placement _⟩

/-- All pair caps in both orientations on every mask, for rank-independent branch laws. -/
theorem World.capOn (M : Finset T.E) (a b : Fin 3) (h : a≠b) {k} (hk : K≤k) :
    PolarScores.Cap M (SortedCore.role T.D a) (SortedCore.role T.D b) k :=
  SortedStrict.starCap T.D (fun i j hij x y => (T.cap i j hij x y).trans hk) M a b h

end Erdos104.SortedWorld
