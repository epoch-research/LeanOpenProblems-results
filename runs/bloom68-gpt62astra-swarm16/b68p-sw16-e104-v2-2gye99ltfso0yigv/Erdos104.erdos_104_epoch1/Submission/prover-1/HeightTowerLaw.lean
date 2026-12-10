import Submission.AllSlowTower15
import Submission.RedrawCost15
import Submission.GermFlatten15

/-! Finite-height capture. -/

noncomputable section
set_option linter.style.openClassical false
open Filter Finset
open scoped Classical Erdos104.Gaussian
namespace Erdos104.HeightPurify15
open Pencil CapturedReal HeightMix

theorem allSlow {ι : Type*} (law : MixedFromRedraw.PinnedRedrawBound) (u : Ultrafilter ι)
    {F : IntermediateField ℚ (Germ (u : Filter ι) ℝ)} (p : CommonLine F)
    {κ L a : ℝ} {b N : ℕ} (S : RawTower F κ L a b N) (ha : 0 < a) {H K : ℕ}
    (hits : ∀ᶠ t : ℕ in atTop, let d := S.diagram t
      d.sites.card ^ 2 ≤ K * (SlowTower.slowEdges u p d H).card) :
    ∃ A, ∃ᶠ t : ℕ in atTop, let d := S.diagram t
      d.sites.card ^ 2 ≤ (4*(K+1)) * (univ.filter fun e : d.centers =>
        ∀ j, FFPool.bounded p.C A (p.site (d.slot e j))).card := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  exact on_tower u p S ha (sparse_of_redraw law (GermFlatten15.prodUltra u U)
    (GermFlatten15.flatten u U F.val.toRingHom) (boundedSubfield U p.hB_control)) hits

end Erdos104.HeightPurify15
