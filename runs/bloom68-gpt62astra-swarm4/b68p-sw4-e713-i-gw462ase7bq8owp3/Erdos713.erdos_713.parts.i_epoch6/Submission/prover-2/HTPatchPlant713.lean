import Submission.HTPatchPlantDense713
import Submission.HTPatchPlantTrees713

/-! Plant the universal patch template in a positive-density relation of robust
links. The one deletion budget is independent of the density. -/
open Finset Filter
open scoped Classical
namespace HTTrain713

-- Use the argument `Symmetric C` of the client API (rather than a typeclass).
set_option linter.deprecated false in
/-- Positive density of robust links on minimum-degree pools forces a support
copy of the entire subdivided core with its private depth-three trees. -/
theorem exists_support_copy (b h c : ℕ) :
    ∃ t : ℕ, ∀ μ : ℝ, 0 < μ → ∀ᶠ n : ℕ in atTop,
      ∀ (R C : Fin n → Fin n → Prop) (X Y : Finset (Fin n)),
        Symmetric C → (∀ x, C x x) → (∀ x, (univ.filter (C x)).card ≤ c) →
        (∀ x y, R x y → ¬ C x y) → MinPool R X Y t →
        μ * (n : ℝ)^2 ≤ ((relset (Link R X Y t)).card : ℝ) → Nonempty (SupportCopy b h R C) := by
  let t := Fintype.card (Place b h) * c
  have hcard : Fintype.card (Core b) ≤ Fintype.card (Place b h) := Fintype.card_le_of_injective
    (fun a : Core b => (a, (Twig.root : Twig h))) (fun _ _ eq => congrArg Prod.fst eq)
  refine ⟨t,fun μ hμ => ?_⟩
  filter_upwards [Plant.dense_rectangle (t+1) μ hμ] with n rect
  intro R C X Y hsym _ hdeg hRC hm hlinks
  obtain ⟨A,B,hA,hB,hrect⟩ := rect (Link R X Y t) hlinks
  obtain ⟨core⟩ := Plant.plant_core hsym hdeg (Nat.mul_le_mul_right c hcard) hRC hA hB hrect
  exact Plant.plant_trees hsym hdeg (le_refl t) hm core

end HTTrain713
