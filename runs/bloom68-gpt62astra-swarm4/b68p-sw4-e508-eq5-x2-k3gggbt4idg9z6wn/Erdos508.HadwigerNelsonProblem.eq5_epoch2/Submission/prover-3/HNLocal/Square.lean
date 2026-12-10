import Submission.HNLocal.SquareGap
import Submission.HNLocal.SquarePositive

/-! Square obstruction: user-facing one-period and core specializations. -/
namespace HNLocal.Square
open Set MeasureTheory Filter Metric Complex HNLocal.Trace
open scoped ENNReal Topology

variable {A B : Set ℝ} {p : ℂ} {S : Set ℂ}

/-- Restricted-product spelling of the explicit color input. -/
theorem sumOn_iff_restrict (hA : MeasurableSet A) (hB : MeasurableSet B) : SumOn p A B S ↔
    ∀ᵐ q ∂volume.restrict (A ×ˢ B), p + phase q.1 + phase q.2 ∈ S := by
  rw [ae_restrict_iff' (hA.prod hB)]
  constructor
  · intro h; exact h.mono fun _ hq ⟨ha,hb⟩ => hq ha hb
  · intro h; exact h.mono fun _ hq ha hb => hq ⟨ha,hb⟩

/-- For periodic strata the input pair law need only hold on one fundamental square,
which may be taken to be `(0,2π] × (0,2π]`. -/
theorem SumOn.of_angular (hA : MeasurableSet A) (hB : MeasurableSet B) (hS : MeasurableSet S)
    (hpa : Function.Periodic (fun s => s ∈ A) period) (hpb : Function.Periodic (fun t => t ∈ B) period)
    (h : ∀ᵐ q ∂angular.prod angular, q.1 ∈ A → q.2 ∈ B → p + phase q.1 + phase q.2 ∈ S) : SumOn p A B S := by
  let P (s t : ℝ) := s ∈ A → t ∈ B → p + phase s + phase t ∈ S
  have hf : ∀ᵐ s ∂angular, ∀ᵐ t : ℝ, P s t := by
    filter_upwards [Measure.ae_ae_of_ae_prod h] with s hs
    exact ae_of_ae_angular (fun t => by simp only [P,hpb t,phase_periodic t]) hs
  have hh : ∀ᵐ s : ℝ, ∀ᵐ t : ℝ, P s t :=
    ae_of_ae_angular (fun s => by simp only [P,hpa s,phase_periodic s]) hf
  have hmeas : MeasurableSet {q : ℝ × ℝ | P q.1 q.2} :=
    (hA.preimage measurable_fst).imp ((hB.preimage measurable_snd).imp
      (hS.preimage (by fun_prop : Measurable (fun q : ℝ × ℝ => p + phase q.1 + phase q.2))))
  exact (Measure.ae_prod_iff_ae_ae hmeas).2 hh

/-- The color-4 case is `i := (4 : Ink)`. No additional certificate for the null ball is
required once inactivity of the fifth label has been proved. -/
theorem gaps_of_inactive {C : Ink → Set ℂ} (hC : Core C) {i : Ink} (hi : ¬Active C p i)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hs : SumOn p A B (C i))
    (hpA : 0 < angular A) (hpB : 0 < angular B) : SupportGaps A B := by
  obtain ⟨r,hr,hnull⟩ := null_ball_of_inactive hC hi
  exact support_gaps_of_period hA hB (hC.meas i) (hC.indep i) hs hpA hpB hr hnull

end HNLocal.Square
