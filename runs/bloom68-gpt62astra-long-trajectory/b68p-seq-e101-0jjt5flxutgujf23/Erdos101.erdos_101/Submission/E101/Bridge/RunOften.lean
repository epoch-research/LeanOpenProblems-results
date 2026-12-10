import Submission.E101.Bridge.LocalFirst

/-! One realization passes cofinally many of a uniformly positive sequence
of finite tests. This is just continuity from above for their tail unions. -/
namespace E101.Bridge.Run
open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

/-- The witnesses of `P` need not be measurable choices. Only the passing
events are required measurable. `regular` can include any conull demands
on the common drawing, e.g. simultaneous metric patch liftability. -/
theorem often_on_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : ℕ → Ω → Prop} {G : Ω → Prop} (regular : ∀ᵐ z ∂μ, G z) {p : ℝ} (pos : 0 < p)
    (events : ∀ᶠ n : ℕ in atTop, ∃ E : Set Ω, MeasurableSet E ∧ p ≤ μ.real E ∧ ∀ᵐ z ∂μ, z ∈ E → P n z) :
    ∃ z, G z ∧ ∃ᶠ n in atTop, P n z := by
  obtain ⟨N,h⟩ := eventually_atTop.mp events
  choose E meas big good using fun k : ℕ => h (N+k) (Nat.le_add_right ..)
  let tail (k : ℕ) := ⋃ j ≥ k, E j
  have inc (k) : E k ⊆ tail k := subset_iUnion₂_of_subset k le_rfl Subset.rfl
  have anti : Antitone tail := fun _ _ le => iUnion₂_subset fun j hj => subset_iUnion₂_of_subset j (le.trans hj) Subset.rfl
  have mt k : MeasurableSet (tail k) := MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => meas j
  have mass : ENNReal.ofReal p ≤ μ (⋂ k, tail k) := by
    rw [anti.measure_iInter (fun k => (mt k).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
    exact le_iInf fun k => ((ENNReal.ofReal_le_ofReal (big k)).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))).trans (measure_mono (inc k))
  obtain ⟨z,hz,hg,hz'⟩ := ((frequently_ae_mem_iff.mpr ((ENNReal.ofReal_pos.mpr pos).trans_le mass).ne').and_eventually (regular.and (ae_all_iff.mpr good))).exists
  refine ⟨z,hg,frequently_atTop.mpr fun n => ?_⟩
  obtain ⟨j,le,mem⟩ := mem_iUnion₂.mp (mem_iInter.mp hz n)
  exact ⟨N+j,le.trans (Nat.le_add_left ..),hz' j mem⟩

end
end E101.Bridge.Run
