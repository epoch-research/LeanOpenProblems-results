import Submission.HNLocal.SquareChord

/-! The common-support geometric obstruction for square types. -/
namespace HNLocal.Square
open Set MeasureTheory Filter Metric Complex HNLocal.Trace
open scoped ENNReal Topology

variable {A B : Set ℝ} {S : Set ℂ} {p : ℂ}

/-- No pair of *closed support* directions in `A` determines an exact unit chord.
The companion type need only have positive measure. Countably many Fubini-good sections
are fixed first; the perturbation then takes place entirely inside their common good set. -/
theorem no_unit_left (hA : MeasurableSet A) (hS : MeasurableSet S) (hind : Independent S)
    (hs : SumOn p A B S) (hpB : 0 < volume B) :
    ∀ a ∈ ess A, ∀ b ∈ ess A, dist (phase a) (phase b) ≠ 1 := by
  intro a ha b hb hunit
  obtain ⟨x,hx,hxa⟩ := hs.good_seq hA ha
  obtain ⟨y,hy,hyb⟩ := hs.good_seq hA hb
  let E := {t : ℝ | ∀ n, p + phase (x n) + phase t ∈ S ∧ p + phase (y n) + phase t ∈ S}
  have hE : MeasurableSet E := by
    simp only [E, ofPred_forall]; apply MeasurableSet.iInter; intro n
    exact (hS.preimage (by fun_prop : Measurable (fun t => p + phase (x n) + phase t))).inter
      (hS.preimage (by fun_prop : Measurable (fun t => p + phase (y n) + phase t)))
  have hBE : B ≤ᵐ[volume] E := by
    filter_upwards [ae_all_iff.2 hx,ae_all_iff.2 hy] with t htx hty ht n
    exact ⟨htx n ht,hty n ht⟩
  have hpE := hpB.trans_le (measure_mono_ae hBE)
  let d (n : ℕ) := phase (x n) - phase (y n)
  have hd : Tendsto d atTop (𝓝 (phase a - phase b)) :=
    (continuous_phase.continuousAt.tendsto.comp hxa).sub (continuous_phase.continuousAt.tendsto.comp hyb)
  obtain ⟨n,t,ht,t',ht',hn⟩ := (hd.eventually (chord_near_unit hE hpE (by simpa [dist_eq_norm] using hunit))).exists
  apply hind _ ((ht n).1) _ ((ht' n).2)
  rw [dist_eq_norm, show (p + phase (x n) + phase t) - (p + phase (y n) + phase t') =
      d n + phase t - phase t' by dsimp [d]; ring,hn]

/-- The same closed-support obstruction with the second type repeated. -/
theorem no_unit_right (hB : MeasurableSet B) (hS : MeasurableSet S) (hind : Independent S)
    (hs : SumOn p A B S) (hpA : 0 < volume A) :
    ∀ a ∈ ess B, ∀ b ∈ ess B, dist (phase a) (phase b) ≠ 1 :=
  no_unit_left hB hS hind hs.swap hpA

/-- Pointwise conclusions on real lifts. Each excludes limiting contacts, not merely
positive-measure intersections. Opposites are excluded in both orders without invoking
periodicity; no claim of boundary separation for the third, special stratum is needed. -/
structure SupportGaps (A B : Set ℝ) : Prop where
  left_step : ∀ a ∈ ess A, a + step ∉ ess A
  right_step : ∀ b ∈ ess B, b + step ∉ ess B
  left_opposite : ∀ a ∈ ess A, a + Real.pi ∉ ess B
  right_opposite : ∀ b ∈ ess B, b + Real.pi ∉ ess A

/-- Geometric input for the finite six-word compatibility check. -/
theorem support_gaps (hA : MeasurableSet A) (hB : MeasurableSet B) (hS : MeasurableSet S)
    (hind : Independent S) (hs : SumOn p A B S) (hpA : 0 < volume A) (hpB : 0 < volume B)
    {r : ℝ} (hr : 0 < r) (hnull : volume (ball p r ∩ S) = 0) : SupportGaps A B where
  left_step a ha ha' := no_unit_left hA hS hind hs hpB _ ha _ ha' (chord_step a)
  right_step b hb hb' := no_unit_right hB hS hind hs hpA _ hb _ hb' (chord_step b)
  left_opposite := opposite_excluded hA hB hs hr hnull
  right_opposite := opposite_excluded hB hA hs.swap hr hnull

/-- Convenience interface when positivity was proved on one period `Ioc 0 (2*π)`. -/
theorem support_gaps_of_period (hA : MeasurableSet A) (hB : MeasurableSet B) (hS : MeasurableSet S)
    (hind : Independent S) (hs : SumOn p A B S) (hpA : 0 < angular A) (hpB : 0 < angular B)
    {r : ℝ} (hr : 0 < r) (hnull : volume (ball p r ∩ S) = 0) : SupportGaps A B :=
  support_gaps hA hB hS hind hs (hpA.trans_le (Measure.restrict_le_self _))
    (hpB.trans_le (Measure.restrict_le_self _)) hr hnull

/-- An inactive label of a proper core is planar-null on some positive-radius ball at `p`. -/
theorem null_ball_of_inactive {C : Ink → Set ℂ} (hC : Core C) {i : Ink} (hi : ¬Active C p i) :
    ∃ r > 0, volume (ball p r ∩ C i) = 0 := by
  simp only [Active,not_forall,not_lt,nonpos_iff_eq_zero,exists_prop] at hi
  obtain ⟨r,hr,δ,hδ,hnull⟩ := hi
  refine ⟨r,hr,measure_mono_null ?_ hnull⟩
  rintro x ⟨hx,hc⟩
  refine ⟨hx,?_⟩
  change mass (C i) x < δ
  rwa [mass_zero_of_mem (hC.indep i) hc]

end HNLocal.Square
