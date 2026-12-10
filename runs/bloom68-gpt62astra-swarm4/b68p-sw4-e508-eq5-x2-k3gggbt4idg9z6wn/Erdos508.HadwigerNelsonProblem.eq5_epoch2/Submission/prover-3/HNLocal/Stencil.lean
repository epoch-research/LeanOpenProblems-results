import Submission.HNLocal.Compact49DropIn
import Submission.HNLocal.StencilPlacement

namespace HNLocal
open Set MeasureTheory

/-- Local five-label obstruction at a prescribed center. The input types are
exactly the interfaces of `trace_lists`, `trace_expose`, and `trace_omit_active`. -/
theorem stencil_not_all_active {C : Ink → Set ℂ} (hC : Core C) (p : ℂ)
    (hsize : ∀ᵐ t : ℝ, (lists C p t).Nonempty ∧ (lists C p t).card ≤ 2)
    (hex : ∀ᵐ t : ℝ, ∀ i, Expose (lists C p) (Active C p) t i →
      ¬Expose (lists C p) (Active C p) (t+step) i)
    (hom : ∀ i, Active C p i → CanOmit (lists C p) {i}) : ¬∀ i, Active C p i := by
  intro hall
  obtain ⟨D,hD⟩ := Stencil.assignment_of_pairs hC p (Stencil.pairs_of_all_active hall hsize hex hom)
  exact Stencil.no_assignment D hD

/-- Cardinality formulation with `1 ≤ card ≤ 2`. -/
theorem stencil_not_all_active_of_card {C : Ink → Set ℂ} (hC : Core C) (p : ℂ)
    (hsize : ∀ᵐ t : ℝ, 1 ≤ (lists C p t).card ∧ (lists C p t).card ≤ 2)
    (hex : ∀ᵐ t : ℝ, ∀ i, Expose (lists C p) (Active C p) t i →
      ¬Expose (lists C p) (Active C p) (t+step) i)
    (hom : ∀ i, Active C p i → CanOmit (lists C p) {i}) : ¬∀ i, Active C p i :=
  stencil_not_all_active hC p (hsize.mono fun _ h => ⟨Finset.card_pos.1 h.1,h.2⟩) hex hom

/-- End-to-end §2 from the selector interface, with no independent placement or
trace-stability hypothesis. -/
theorem stencil_inactive {C : Ink → Set ℂ} (hC : Core C) (hno : ∀ p, NoAlt (lists C p))
    (p : ℂ) : ¬∀ i, Active C p i :=
  stencil_not_all_active hC p (trace_lists hC hno p) (trace_expose hC hno p)
    (fun _ hi => trace_omit_active hC hi)

end HNLocal
