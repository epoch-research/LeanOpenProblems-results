import Submission.E101.Model.CarrierCodes

/-! # Continuous initial charts on the rational speed ports -/
namespace E101.Model
open Process Stationary MeasureTheory Matrix
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}

/-- Continuous payload chart on `port × ℝᵇ`; the mark types are unchanged by
the mask. In particular their standard Borel and topological instances are
not needed as new hypotheses after reducing the dimension. -/
theorem exists_payload_carriers (P : SpeedPorts) (D : IsDrawing μ gap X) {b : ℕ}
    (M : StaticMarks μ X (fun i => P.Carrier i × Coeff b)) (aff : M.AffineOnRows (fun _ => Prod.snd)) :
    ∃ H : RowMask D, let T := H.setup M (fun _ => Prod.snd) (fun _ => measurable_snd) aff
      Nonempty (PureCarriers T.law) ∧ ∀ i, Continuous (T.law.feature i) := by
  obtain ⟨H,pure⟩ := exists_pureCarriers D M _ (fun _ => measurable_snd) aff
  exact ⟨H,pure,(H.marks M).continuous_reducedFeature H.drawing _ (fun _ => continuous_snd)⟩

/-- Attach the two initial named channels `(1,v)` to the speed marks by
`withPayload`, keeping the physical speed as the first mark projection. -/
def initialMarks (P : SpeedPorts) (D : IsDrawing μ gap (P.retain ∘ X)) :
    StaticMarks μ (P.retain ∘ X) (fun i => P.Carrier i × Coeff 2) :=
  let M := P.retainedMarks D
  let lab z p i : Coeff 2 := ![1, (M.mark z p i : ℝ)]
  M.withPayload lab (fun p i => by
    apply measurable_pi_lambda; intro j; fin_cases j
    · exact measurable_const
    · exact measurable_subtype_coe.comp (M.measurable_mark p i))
    (M.named.mono fun z hz p q i bit => by simp only [lab,hz p q i bit])
    (fun g => (M.covariant g).mono fun z hz p i hl => by simp only [lab,hz p i hl])

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
theorem affine_initialMarks (P : SpeedPorts) (D : IsDrawing μ gap (P.retain ∘ X)) :
    (initialMarks P D).AffineOnRows (fun _ => Prod.snd) := by
  filter_upwards [(P.retainedMarks D).speed_eq] with z hs hl
  refine ⟨![0,-1],![1,0],fun i => ?_⟩; funext j; fin_cases j
  · simp [initialMarks,StaticMarks.withPayload,StaticMarks.code]
  · have e : ((P.retainedMarks D).mark z 0 i : ℝ) = _ := hs 0 i hl
    simpa [initialMarks,StaticMarks.withPayload,StaticMarks.code] using e

/-- Start from the active unmarked drawing at positive gap. Both mask steps
use the given law. The scalar speed and the reduced feature are continuous
functions of the same port/payload marks. -/
theorem exists_initial_carriers (D : IsDrawing μ gap X) (hg : 0 < gap) :
    ∃ P : SpeedPorts, ∃ D' : IsDrawing μ gap (P.retain ∘ X), ∃ H : RowMask D',
      let T := H.setup (initialMarks P D') (fun _ => Prod.snd) (fun _ => measurable_snd) (affine_initialMarks P D')
      Nonempty (PureCarriers T.law) ∧ (∀ i, Continuous (T.law.speed i)) ∧ ∀ i, Continuous (T.law.feature i) := by
  obtain ⟨P,D'⟩ := D.exists_speedPorts hg
  obtain ⟨H,pure,c⟩ := exists_payload_carriers P D' _ (affine_initialMarks P D')
  exact ⟨P,D',H,pure,fun _ => continuous_subtype_val.comp continuous_fst,c⟩

end
end E101.Model
