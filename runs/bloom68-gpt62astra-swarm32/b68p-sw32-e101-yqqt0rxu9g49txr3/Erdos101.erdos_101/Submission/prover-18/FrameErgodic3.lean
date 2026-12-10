import Submission.FlexNamed3
import Submission.ErgodicDecomp32
/-! # An ergodic bounded named frame over the very same base law
-/
namespace FrameErgodic3
open MeasureTheory ProbabilityTheory Erdos101.Decomp Erdos101.Ordinary29
open FlexOrdinary3 FlexNamed3 FlexChoice3 BoundedFrame3
variable {Γ X Y Z : Type*} [AddGroup Γ] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [AddAction Γ X] [AddAction Γ Y]
theorem ae_component_factor [MeasurableSpace.CountablyGenerated X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd Γ X μ]
    {ν : Measure Y} {ρ : Measure Z} (K : Kernel Z Y) [IsMarkovKernel K]
    (hmix : ⇑K ∘ₘ ρ = ν) (hinv : ∀ᵐ s ∂ρ, ∀ t : Γ, MeasurePreserving (t +ᵥ ·) (K s) (K s))
    {f : Y → X} (hf : MeasurePreserving f ν μ) (he : ∀ (t : Γ) y, f (t +ᵥ y) = t +ᵥ f y)
    (hp : ∀ t : Γ, MeasurePreserving (t +ᵥ ·) μ μ) {P : Y → Prop} (hP : ∀ᵐ y ∂ν, P y) :
    ∀ᵐ s ∂ρ, MeasurePreserving f (K s) μ ∧ ∀ᵐ y ∂K s, P y := by
  let : SMulInvariantMeasure (Multiplicative Γ) X μ :=
    ⟨fun t _ hs => (hp t.toAdd).measure_preimage hs.nullMeasurableSet⟩
  let : ErgodicSMul (Multiplicative Γ) X μ :=
    ⟨ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := Γ)⟩
  have hm := component_factor_marginal (G := Multiplicative Γ) K hmix hinv f hf he hp
  filter_upwards [hm, Measure.ae_ae_of_ae_comp (hmix.symm ▸ hP)] with s hs hPs
  exact ⟨⟨hf.measurable, hs⟩, hPs⟩
def HasComponents (Γ : Type*) [AddGroup Γ] {Y : Type*} [MeasurableSpace Y] [AddAction Γ Y]
    (ν : Measure Y) : Prop :=
  ∃ (ρ : Measure Parameter) (K : Kernel Parameter Y), IsProbabilityMeasure ρ ∧ IsMarkovKernel K ∧
    ⇑K ∘ₘ ρ = ν ∧ ∀ᵐ s ∂ρ, ErgodicVAdd Γ Y (K s) ∧ ∀ t : Γ, MeasurePreserving (t +ᵥ ·) (K s) (K s)
theorem components_plane [AddAction Plane Y] [StandardBorelSpace Y] [MeasurableVAdd₂ Plane Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hp : ∀ t : Plane, MeasurePreserving (t +ᵥ ·) ν ν) :
    HasComponents Plane ν := by
  let := nonempty_of_isProbabilityMeasure ν
  obtain ⟨c,hm,_,hmix,hcomp⟩ := ergodic_decomposition_plane hp
  exact ⟨ν.map c, condDistrib id c ν, Measure.isProbabilityMeasure_map hm.aemeasurable,
    inferInstance, hmix, hcomp.mono fun _ hs => ⟨hs.1, hs.2.1⟩⟩
section Named
variable [MeasurableSpace Γ] [StandardBorelSpace X] {v : Γ →+ Plane}
  {μ : Measure X} [IsProbabilityMeasure μ] (O : OrdinaryModel v μ)
abbrev HasErgodicFrame : Prop :=
  ∃ (k : ℕ) (η : Measure (X × LabelFrame k)) (hη : IsProbabilityMeasure η),
    letI := hη
    letI := frameAct O k
    ErgodicVAdd Γ (X × LabelFrame k) η ∧ ∃ (N : OrdinaryModel v η) (F : Frame N.layout η k),
      MeasurePreserving Prod.fst η μ ∧ N.layout = pullLayout O.layout measurable_fst ∧
      (∀ g z i, N.lineMove.perm g z i = O.lineMove.perm g z.1 i) ∧
      (∀ g z e, N.eventMove.perm g z e = O.eventMove.perm g z.1 e) ∧
      (∀ z i j, F.rows z i j = z.2 j i) ∧
      ∀ (g : Γ) z i, F.rows (g +ᵥ z) (N.lineMove.perm g z i) = F.rows z i
variable [ErgodicVAdd Γ X μ]
theorem exists_named_frame_of_components
    (hfinite : ∀ᵐ x ∂μ, FiniteDimensional ℝ (activeSpace O.layout x))
    (dec : ∀ (k : ℕ) (ν : Measure (X × LabelFrame k)) [IsProbabilityMeasure ν],
      letI := frameAct O k
      (∀ t : Γ, MeasurePreserving (t +ᵥ ·) ν ν) → HasComponents Γ ν) : HasErgodicFrame O := by
  obtain ⟨k,ν,hν,N,F,hfst,hl,hn,hr,hcov⟩ := FlexNamed3.exists_named_frame O hfinite
  let := frameAct O k
  let := hν
  obtain ⟨ρ,K,hρ,hK,hmix,hcomp⟩ := dec k ν N.preserving
  let := hρ
  let := hK
  have hkeep := ae_component_factor K hmix (hcomp.mono fun _ h => h.2) hfst
    (fun _ _ => rfl) O.preserving F.good
  obtain ⟨s, ⟨he,hpres⟩, hπ, hg⟩ := (hcomp.and hkeep).exists
  let N' := pullModel O hπ (frameAct_joint O k) hpres (fun _ _ => rfl)
  let F' : Frame N'.layout (K s) k :=
    ⟨F.rows, F.read, F.rows_meas, F.read_meas, by
      change ∀ᵐ z ∂K s, Good (pullLayout O.layout measurable_fst) z (F.rows z) (fun w => F.read (z,w))
      rw [← hl]
      exact hg⟩
  refine ⟨k, K s, inferInstance, he, N', F', hπ, rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, hr, fun t z i => ?_⟩
  change F.rows (t +ᵥ z) (O.lineMove.perm t z.1 i) = F.rows z i
  rw [← hn]; exact hcov t z i
end Named
theorem exists_named_frame_plane [StandardBorelSpace X] [AddAction Plane X] {v : Plane →+ Plane}
    {μ : Measure X} [IsProbabilityMeasure μ] (O : OrdinaryModel v μ) [ErgodicVAdd Plane X μ]
    (hfinite : ∀ᵐ x ∂μ, FiniteDimensional ℝ (activeSpace O.layout x)) : HasErgodicFrame O := by
  apply exists_named_frame_of_components O hfinite
  intro k ν hν
  let := frameAct O k
  let : MeasurableVAdd₂ Plane (X × LabelFrame k) := ⟨frameAct_joint O k⟩
  exact components_plane
end FrameErgodic3
