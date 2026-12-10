import Submission.LiftedQuartic

/-! Dense finite rows of labels captured by a common real plane at two genuine snapshots. -/
noncomputable section
namespace Erdos104.PlaneRows
open Finset

open Classical in
structure Row (I : Type*) [Fintype I] (n : ℕ) where
  z : Bool→Fin 3→I→ℂ
  q : Bool→I→ℂ
  inj : Function.Injective (q false)
  unit : ∀ t e r, dist (z t r e) (q t e) = 1
  fourth : ∀ t e, ‖z t 0 e + z t 1 e + z t 2 e - q t e‖ = 1
  proper : ∀ t e, Function.Injective (fun r ↦ (z t r e)^2)
  fixed : ∀ e, z false 0 e = z true 0 e
  moves : ∀ e, (z false 1 e)^2 ≠ (z true 1 e)^2
  size : ∀ i, (univ.image (fun e ↦ (z false i e, z true i e))).card ≤ n
  cap : ∀ x y : ℂ, (univ.filter (fun e ↦ (z false 1 e)^2=x ∧ (z false 2 e)^2=y)).card ≤ 8
  r : ℝ
  s : ℂ
  d : ℝ
  nonzero : r≠0 ∨ s≠0
  plane : ∀ t i e, r*LiftedQuartic.height (z t i e) + 2*(s*(z t i e)^2).re + d=0

end Erdos104.PlaneRows
