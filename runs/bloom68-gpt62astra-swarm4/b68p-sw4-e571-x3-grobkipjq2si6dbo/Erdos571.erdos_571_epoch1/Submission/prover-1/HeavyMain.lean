import Submission.HeavyLift
import Submission.HeavySeed
import Submission.HeavyRec

/-! Negligibility of overabundant short paths in graphs omitting a doubly anchored subdivision. -/

namespace Erdos571.Heavy
open SimpleGraph Finset

theorem single_level (k s l B₀ K : ℕ) (hl : 2 ≤ l) (hlk : l ≤ k) :
    SingleLevel k s l B₀ K := by
  obtain ⟨E,hE,seed⟩ := exists_frame l B₀ K hl
  obtain ⟨C,D₀,h₀,lift⟩ := frame_obstructs k s l E hl hlk hE
  refine ⟨C,D₀,?_⟩
  intro V _ G _ D hD hdeg P hpaths htriple hrich hfree
  by_contra! hdense
  obtain ⟨F⟩ := seed G D (h₀.trans hD) hdeg P C hpaths htriple hrich hdense
  exact hfree (lift G D hD hdeg F)

/-- Given any required relative error `1/K`, most short paths admit an endpoint-fiber cap `B`.
All constants are uniform in the host graph. -/
theorem heavy_main (k s K : ℕ) :
    ∃ B D₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : ℕ), D₀ ≤ D → (∀ v, G.degree v ≤ D) → ¬ Nonempty (DoubleHub G k s) →
      LightFamilies G k D B K :=
  heavy_main_of_level k s K fun l hl hlk B₀ K' ↦ single_level k s l B₀ K' hl hlk

end Erdos571.Heavy
