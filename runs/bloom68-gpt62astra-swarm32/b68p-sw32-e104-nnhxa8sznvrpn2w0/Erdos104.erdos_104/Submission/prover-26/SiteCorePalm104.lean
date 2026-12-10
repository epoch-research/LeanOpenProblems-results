import Submission.SiteCore104
import Submission.DiscretePalm104

/-!
# Three-slot application to the discrete stationary Palm shift

This adapter uses `DiscretePalm.palm_apply` for the site-to-slot weights and
`DiscretePalm.Shift.preserves` for the actual invertible track dynamics. The
measure is the unnormalized `palm`; there is no hidden factor of three or
assumption that different slots move by the same displacement.
-/

namespace Erdos104.SiteCore

open MeasureTheory Set DiscretePalm MarkClock
open scoped ENNReal

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Set Ω}

/-- All three slots have precisely the same active event. -/
theorem uniformWeights_palm (μ : Measure Ω) (A : Set Ω) :
    UniformWeights μ A (palm μ (fun _ : Fin 3 => A)) := by
  intro T hT
  rw [palm_apply _ _ hT, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => congrArg μ (inter_comm {ω | (ω, i) ∈ T} A)

/-- Positive, fully retained sites and bilateral frequency along all their slots,
for the track equivalence *constructed by* the discrete stationary Palm API. -/
theorem exists_site_core_of_shift [AddGroup G] [Countable G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {τ : G → Ω → Ω} (hτ : ∀ g, MeasurePreserving (τ g) μ μ)
    (S : Shift τ (fun _ : Fin 3 => A)) (hB : MeasurableSet B) (hBA : B ⊆ A) (hpos : 0 < μ B)
    (hfin : μ A ≠ ∞ := by finiteness) :
    ∃ C : Core (palm μ (fun _ : Fin 3 => A)) S.equiv (Prod.fst ⁻¹' B) rot, SiteFacts μ A C :=
  (uniformWeights_palm μ A).exists_site_core S.equiv (S.preserves hτ) (S.active_meas 0) hB hBA hpos hfin

end Erdos104.SiteCore
