import Submission.HeightPurify15
import Submission.PencilHeight15Tower

/-! Finite-height capture. -/

noncomputable section
set_option linter.style.openClassical false
open Filter Finset
open scoped Classical Erdos104.Gaussian
namespace Erdos104.HeightPurify15
open Pencil CapturedReal HeightMix

private def asDrawing {R : Type*} [Field R] [CharZero R] (d : CapturedDiagram R) :
    LittleDrawing.Drawing R d.sites (univ : Finset d.centers) d.slot where
  site := id
  center := Subtype.val
  sites_inj := Function.injective_id.injOn
  centers_inj := Subtype.val_injective.injOn
  slots_mem := fun e _ j => d.site_mem e j
  slots_inj := fun e _ => d.distinct e
  unit e _ j := (sqDist_comm _ _).trans (d.bars e j)

theorem on_tower {ι : Type*} (u : Ultrafilter ι)
    {F : IntermediateField ℚ (Germ (u : Filter ι) ℝ)} (p : CommonLine F)
    {κ L a : ℝ} {b N : ℕ} (S : RawTower F κ L a b N) (ha : 0 < a) {H K : ℕ}
    (sp : Sparse (boundedSubfield (Ultrafilter.of (atTop : Filter ℕ)) p.hB_control))
    (hits : ∀ᶠ t : ℕ in atTop, let d := S.diagram t
      d.sites.card ^ 2 ≤ K * (SlowTower.slowEdges u p d H).card) :
    ∃ A, ∃ᶠ t : ℕ in atTop, let d := S.diagram t
      d.sites.card ^ 2 ≤ (4*(K+1)) * (univ.filter fun e : d.centers =>
        ∀ j, FFPool.bounded p.C A (p.site (d.slot e j))).card := by
  have first := PencilHeight15Tower.first_quota u p S hits
  obtain ⟨A,hA⟩ := allSlow_of_staticsparse u F.val.toRingHom _ (Ultrafilter.of_le _) p.hB
    p.hB_control sp (fun t => asDrawing (S.diagram t)) (S.sites_unbounded ha) (fun _ => le_rfl) first
  refine ⟨2*A,PencilHeight15Tower.split_quota u p S ?_⟩
  exact hA.frequently.mono fun t ⟨T,_,hT,hj⟩ => ⟨T,hT,hj⟩

end Erdos104.HeightPurify15
