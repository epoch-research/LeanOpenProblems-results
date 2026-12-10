import Submission.TaggedState29
import Submission.CampbellPair29

/-! Unnormalized roster of all true crossing IDs, including multiplicity at shared sites. -/
namespace Erdos101.IdOccurrences29
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal ProbabilityTheory
variable {Ω B I D T Z : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace I]
  [Countable I] [MeasurableSpace D] [MeasurableSpace T] [MeasurableSpace Z]
noncomputable section

/-- True IDs can be pairs of natural local names. `S i` is the event that ID `i` is in the
closed observation aperture. No measurable enumeration of distinct (possibly shared) sites. -/
def ids {S : I → Set B} (hm : ∀ i, MeasurableSet (S i)) : CampbellPair.Enumeration I B I where
  active := S
  measurable_active := hm
  tag i _ := i
  measurable_tag _ := measurable_const
abbrev idKernel {S : I → Set B} (hm : ∀ i, MeasurableSet (S i)) := (ids hm).kernel

variable {S : I → Set B} (hm : ∀ i, MeasurableSet (S i)) {π : Ω → B} (hπ : Measurable π)

/-- After keeping the ID, arbitrary Borel readouts are allowed to see any fields of the
sample, and each name is counted in its original (new-root) slot. -/
theorem source_map (μ : Measure Ω) [SFinite μ] {F : Ω × I → Z} (hF : Measurable F) :
    (μ ⊗ₘ (idKernel hm).comap π hπ).map F =
      Measure.sum (fun i => (μ.restrict (π ⁻¹' S i)).map (fun x => F (x,i))) := by
  change (CampbellPair.source μ (ids hm).kernel hπ).map F = _
  rw [(ids hm).source_eq_sum (μ := μ) hπ,Measure.map_sum hF.aemeasurable]
  apply congrArg Measure.sum
  funext i
  exact Measure.map_map hF (measurable_id.prodMk measurable_const)

theorem source_ae (μ : Measure Ω) [SFinite μ] {p : Ω × I → Prop}
    (hp : MeasurableSet {z | p z}) (h : ∀ i, ∀ᵐ x ∂μ, π x ∈ S i → p (x,i)) :
    ∀ᵐ z ∂μ ⊗ₘ (idKernel hm).comap π hπ, p z := by
  change ∀ᵐ z ∂CampbellPair.source μ (ids hm).kernel hπ, p z
  rw [(ids hm).source_eq_sum (μ := μ) hπ, Measure.ae_sum_iff]
  intro i
  exact (ae_map_iff ((measurable_id.prodMk measurable_const).aemeasurable) hp).2
    ((ae_restrict_iff' (hπ (hm i))).2 (h i))

abbrev intensity (P : Measure B) (t : B × I → T) := (P ⊗ₘ idKernel hm).map t
open scoped Classical in
theorem intensity_univ (P : Measure B) [SFinite P] {t : B × I → T} (ht : Measurable t) :
    intensity hm P t univ = ∫⁻ b, ∑' i, if b ∈ S i then (1:ℝ≥0∞) else 0 ∂P := by
  rw [intensity,Measure.map_apply ht .univ,preimage_univ,Measure.compProd_apply .univ]
  apply lintegral_congr
  intro b
  rw [idKernel, (ids hm).kernel_apply, preimage_univ, Measure.sum_apply _ .univ]
  apply tsum_congr
  intro i
  by_cases h : b ∈ S i <;> simp [ids,h]

/-- f875 `hstate` exactly, for success-restricted unnormalized source. The actual intensity
`intensity hm P t` need not be identified with a Jacobian here: f875 does that afterwards.
Neither the local count nor the number of distinct types must be uniformly bounded. -/
theorem hstate {μ : Measure Ω} {P : Measure B} [IsFiniteMeasure μ] [IsProbabilityMeasure P]
    {d : Ω → D} (hd : Measurable d) (hj : μ.map (fun x => (π x,d x)) = P.prod (μ.map d))
    {s : Set D} (hs : MeasurableSet s) {t : B × I → T} (ht : Measurable t) :
    let μs := μ.restrict (d ⁻¹' s)
    (μs ⊗ₘ (idKernel hm).comap π hπ).map (fun z => (t (π z.1,z.2),d z.1)) =
      (intensity hm P t).prod (μs.map d) :=
  TaggedState29.success_source_eq (idKernel hm) ((idKernel hm).comap π hπ) hπ hd hj hs ht _
    (.of_forall fun _ => rfl) EventuallyEq.rfl

end
end Erdos101.IdOccurrences29
