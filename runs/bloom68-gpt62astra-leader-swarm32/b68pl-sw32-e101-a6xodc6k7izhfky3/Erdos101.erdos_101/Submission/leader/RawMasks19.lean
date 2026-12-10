import Submission.Arrows9
import Submission.RawResidue10
import Submission.DeepBound19

/-! RawMasks19. -/


namespace Erdos101.RawMasks19

open TauCeti Matrix Arrows9 FFEnd9 LevelSample

variable {k F A J V : Type*} [Field k] [Field F] [Algebra k F]
  [AddCommGroup V] [Module F V] [Fintype A] [Fintype J] {d : ℕ} [Nonempty (Fin d)]

open Classical in
private lemma on_raw_units {I : Type*} [Fintype I] [di : DecidableEq I]
    (P : Matrix I I F → Prop) (h : ∀ M, IsUnit M → P M) :
    let _ : DecidableEq I := fun a b ↦ Classical.propDecidable (a = b)
    ∀ G : (Matrix I I F)ˣ, P G.val := by
  have hd : di = (fun a b : I ↦ Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst di
  exact fun G ↦ h G.val G.isUnit

open Classical in
theorem quads_chartMask (W : Quads F A J V) (U : V ≃ₗ[F] (Fin d → F)) (C : ℕ)
    (rare : ∀ (p : Place k F) (M : Matrix (Fin d) (Fin d) F), IsUnit M →
      ∀ w : Fin d → IsLocalRing.ResidueField p.valuation.integer, w ≠ 0 →
        C * 48 * (RawResidue10.straddle W.x (fun a ↦ decide
          (w ⬝ᵥ LocalGauge26.reduced p.valuation (M *ᵥ U (W.q a)) = 0))).card ≤ cap A) :
    ∀ (p : Place k F) (G : (Matrix (Fin d) (Fin d) F)ˣ) j,
      C * (Levels.mixed (W.arrows U).tag (W.arrows U).src (W.arrows U).tgt
        (DeepBound19.chartMask p (W.arrows U).x G.val j)).card ≤ cap A := by
  let S := W.arrows U
  apply (DeepBound19.mask_cap_iff S.x S.tag S.src S.tgt C (cap A)).mpr
  refine RawResidue10.rare_of_residual_hosts S.x S.nonzero W.x S.host S.tag S.src S.tgt
    (fun e ↦ ⟨e.2.1 0, rfl⟩) (fun e ↦ ⟨e.2.1 (if e.2.2 then 2 else 1), rfl⟩)
    48 C RawResidue10.product_host48 ?_
  exact fun p ↦ on_raw_units _ (rare p)

end Erdos101.RawMasks19
