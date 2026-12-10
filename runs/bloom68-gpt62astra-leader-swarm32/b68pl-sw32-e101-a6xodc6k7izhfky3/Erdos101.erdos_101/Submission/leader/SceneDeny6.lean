import Submission.StencilGoal12
import Submission.SceneStencil27

/-! The intrinsic scene coordinates of a retained rank mask are exactly the
sections needed to test nonconstant stencils on its physical source windows. -/
namespace Erdos101.SceneDeny6
open scoped Classical
open MeasureTheory Filter ComponentApply27 SceneField27 WindowScene12 GainWords13
noncomputable section
variable {A K : Type*} [MeasurableSpace A] [Countable K]
variable (ax : Fin 4 → Fin 2 → K)

/-- With true core witnesses ruled out, stationarity gives the algebraic
holonomy predicate on the actual masked model (not a redraw on the parent). -/
theorem ae_alg (ν : Measure (ComponentApply27.Scene A K)) [IsProbabilityMeasure ν]
    (stationary : ∀ z, MeasurePreserving (ComponentApply27.rolled z) ν ν)
    (reject : ∀ᵐ s ∂ν, ¬ Nonempty (StencilHits12.Witness (SceneStencil27.C ax) s)) :
    ∀ᵐ s ∂ν, (SceneStencil27.C ax).system.alg s :=
  StencilHits12.ae_alg (SceneStencil27.C ax) ν ComponentApply27.rolled stationary
    RankField27.translate SceneStencil27.he (SceneStencil27.hn ax) (SceneStencil27.hm ax) reject

section Pointwise
open Board12 RankRows12 PrimaryGeo12 SeedCoords12 Plot12 AffineSource12
variable {V L O D Y J : Type*} [MeasurableSpace O] [Nonempty Y] {go back : Fin 4 → D}
variable (s : ComponentApply27.Scene (RankLaw27.Meta O D) K)
variable {t : Fin 4 → Board12.Rank → ℤ}
variable {leg : Codes.Legal t (rowCode ax go back s.1) Y J} {cov : Codes.Covered (rowCode ax go back s.1)}
variable {atSite : V ↪ Occ ax go back s.1} {Q : Set V}
local instance ord : LinearOrder (RankField27.F s.1) := RankField27.order s.1
local instance strict : IsStrictOrderedRing (RankField27.F s.1) := RankField27.field_strict s.1

/-- Reject a proposed nonalgebraic stencil at this selected scene. Its
coordinate inclusion and all physical reads are supplied, not hypotheses. -/
theorem deny (c : WindowScene12.Core L leg cov atSite Q)
    (sv : FieldGeo27.Matches s.1) (ad : FieldGeo27.Admits ax s.1)
    (mark : ∀ g, s.2 g = true → ∃ e ∈ Q, (atSite e).val = g)
    (disk : ∀ e ∈ Q, ∀ R : ℝ, ‖Plot12.pos (atSite e).val‖ ≤ 2*R → e ∈ c.O R)
    (terminal : ∀ (P : c.Family (RankField27.coords s.1))
      (_emb : Core.masked atSite Q (RankField27.coords s.1) →+* ℝ) [Nonempty (Subtype c.keep)]
      (m : ℕ) (roots : ℕ → Finset Board12.Rank),
      ¬ Nonempty (Motifs P.scene.liftData (Fin (m+1)) (fun n => ↥(roots n)))) :
    ¬ Nonempty (StencilHits12.Witness (SceneStencil27.C ax) s) :=
  StencilHits12.deny (RankField27.diag s.1) c (RankField27.coords s.1) sv ad
    (C := SceneStencil27.C ax) (w := s)
    (@RingHom.toRatAlgHom (E s) (RankField27.F s.1) _ _ OreLocalization.instAlgebra DivisionRing.toRatAlgebra
      (@AlgHom.toRingHom ℚ (E s) (RankField27.F s.1) _ _ _ OreLocalization.instAlgebra OreLocalization.instAlgebra
        (SceneField27.into s)))
    (SceneStencil27.reads ax s) mark disk terminal

end Pointwise
end
end Erdos101.SceneDeny6
