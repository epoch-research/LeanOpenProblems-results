import Submission.PlaneModelInterface
import Submission.ProjectionUpper

/-! # The plane-model interface instantiated with the norm witness of a finite projection. -/
namespace Erdos1083.NormField

theorem FiniteProjection.exists_plane_model {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L]
    {d : ℕ} [NeZero d] (x : Fin d → L) (c : Fin 1 → Fin d → k)
    (hx : base k x = ⊤) (hp : FiniteProjection c x) :
    ∃ b : k, let u := ∑ j : Fin d, algebraMap k L b ^ j.val * x j
      let y := linParam c x
      let F := base k y
      IntermediateField.adjoin F ({u} : Set L) = ⊤ ∧
        Nonempty (PlaneModel.Model (k := k) x (y 0) u (Module.finrank F L)) :=
  PlaneModel.model_of_curve_normalization x (linParam c x) hx hp.basis.1 hp.finite
    hp.exists_norm_polynomial

end Erdos1083.NormField
