import Submission.FlexOrdinary3
import Submission.Scratch.RulerFlex12
/-! # From finite ruler closure to the ordinary active flex space
-/
namespace FlexSeed3
open Erdos101 Erdos101.Ordinary29 FlexOrdinary3 MeasureTheory
abbrev parents {I J : Type*} (s : Sample I J) : RulerSeed.Rule I :=
  RulerSeed.fourParents (fun e => Set.range (s.edge e))
    (fun i => (s.coeff i).1) (fun e => (s.pos e).1)
variable {X : Type*} [MeasurableSpace X] (D : Layout X) (x : X)
theorem activeSpace_eq_flexSpace : activeSpace D x = RulerBridge.flexSpace
    (fun e => Set.range ((D.sample x).edge e)) (fun i => ((D.sample x).coeff i).1) := by
  apply Submodule.ext
  intro w
  change (∀ e : D.event x, FlexOrdinary3.Aff _ _) ↔ RulerBridge.Supported _ _ w
  simp only [FlexOrdinary3.Aff, RulerBridge.Supported, Set.forall_mem_range, Layout.sample]
section Seed
variable {S : Finset (D.line x)} (cover : ∀ i, RulerSeed.Reached S (parents (D.sample x)) i)
include cover
theorem finiteDim_of_seed : FiniteDimensional ℝ (activeSpace D x) :=
  RulerBridge.finiteDimensional_of_supported cover (activeSpace_eq_flexSpace D x).le
end Seed
theorem ae_finiteDim_of_seed {P : Measure X}
    (hruler : ∀ᵐ x ∂P, ∃ S : Finset (D.line x), ∀ i, RulerSeed.Reached S (parents (D.sample x)) i) :
    ∀ᵐ x ∂P, FiniteDimensional ℝ (activeSpace D x) := by
  filter_upwards [hruler] with x ⟨S, hS⟩
  exact finiteDim_of_seed D x hS
end FlexSeed3
