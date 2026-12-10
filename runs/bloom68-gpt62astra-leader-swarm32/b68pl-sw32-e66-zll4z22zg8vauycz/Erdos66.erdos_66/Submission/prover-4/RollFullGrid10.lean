import Submission.Mass12
import Submission.RollNormStage10

/-! # Linking normalized grid counts to the actual ordered near-epoch densities -/

namespace Erdos66.Roll.Near12
open Finset Filter
lemma density_eq_cycleDensity (M : Model) (n t s : ℕ) (B : ℕ → ℕ → Prop) : density M n t s B = M.cycleDensity (M.U (max t s)) t s B n := by
  classical
  rw [M.cycleDensity_eq_card]
  simp only [density,cycle,mask,comp]
  congr 5
  refine @Finset.filter_congr ℕ _ _ ?_ ?_ _ ?_
  intro i _; rfl

lemma full_of_grid_close (M : Model) (G : Grid9)
    (hl : M.left = G.left) (hb : M.b = G.buffer) (hk : M.k = G.k)
    {ε : ℕ → ℝ} (H : M.meets G.width G.round (Norm10.stageGood ε))
    (hg : ∀ᶠ v : ℕ in atTop, ∀ r ∈ Icc (v-1) v, ∀ s ∈ Icc (v-1) v, Norm10.GridClose M r s) :
    Full M G.width ε := by
  simpa only [Full, density_eq_cycleDensity] using Norm10.eventual_near M G hl hb hk H hg

#print axioms density_eq_cycleDensity
#print axioms full_of_grid_close
end Erdos66.Roll.Near12
