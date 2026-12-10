import Submission.PencilHeight15
import Submission.SlowTower

/-! Finite-height capture. -/
set_option linter.style.openClassical false

namespace Erdos104.PencilHeight15Tower

open Filter CapturedReal Pencil HeightMix
open scoped Classical Erdos104.Gaussian

variable {ι : Type*} (u : Ultrafilter ι)
  {F : IntermediateField ℚ (Germ (u : Filter ι) ℝ)} (p : CommonLine F)
  {κ L a : ℝ} {b N : ℕ}

theorem first_hit {d : CapturedDiagram F} {e : d.centers} {H : ℕ}
    (he : e ∈ SlowTower.slowEdges u p d H) :
    ∃ j : Fin 3, siteHeight p.hB (d.slot e j) ≤ 2 * H := by
  obtain ⟨j,hj⟩ := (SlowTower.mem_slowEdges u p).mp he
  exact ⟨j,p.cart_of_split hj⟩

theorem first_quota (S : RawTower F κ L a b N) {H K : ℕ}
    (hits : ∀ᶠ t : ℕ in atTop, let d := S.diagram t
      d.sites.card^2 ≤ K * (SlowTower.slowEdges u p d H).card) :
    ∀ᶠ t : ℕ in atTop, let d := S.diagram t
      d.sites.card^2 ≤ K * (Finset.univ.filter fun e : d.centers =>
        ∃ j, siteHeight p.hB (d.slot e j) ≤ 2 * H).card := by
  refine hits.mono fun t ht => ht.trans (Nat.mul_le_mul_left K (Finset.card_le_card ?_))
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, first_hit u p he⟩

theorem split_quota (S : RawTower F κ L a b N) {H K : ℕ}
    (retained : ∃ᶠ t : ℕ in atTop, let d := S.diagram t
      ∃ T : Finset d.centers, d.sites.card^2 ≤ K * T.card ∧
        ∀ e ∈ T, ∀ j, siteHeight p.hB (d.slot e j) ≤ H) :
    ∃ᶠ t : ℕ in atTop, let d := S.diagram t
      d.sites.card^2 ≤ K * (Finset.univ.filter fun e : d.centers =>
        ∀ j, FFPool.bounded p.C (2 * H) (p.site (d.slot e j))).card := by
  refine retained.mono ?_
  intro t ht
  obtain ⟨T,hT,hb⟩ := ht
  refine hT.trans (Nat.mul_le_mul_left K (Finset.card_le_card ?_))
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => p.split_of_cart (hb e he j)⟩

end Erdos104.PencilHeight15Tower
