import Submission.Scratch.StageScreen20

/-! The three fields of StageResult20.Certified with only its window deconstructed.
`X = W.Site`, `y = W.decode`, `s = W.siteLaw`, `dom = W.domain`. This input carries
NO conditional pair-law or conclusion of rigidity. It can be checked before linking
StageResult20 and the terminal's separate dependency trees. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Erdos101.PhysicalInput26
open PairAperture PairAperture.Ordinary StageScreen20 FrozenPair SitePalm
set_option synthInstance.maxSize 4096

abbrev Root (Ω H X V : Type*) := Ω × H × X × (ℕ → V)
variable {Ω H₀ X V Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace H₀] [MeasurableSpace X] [MeasurableSpace V]

abbrev law (ρ : ProbabilityMeasure (Root Ω H₀ X V)) := ρ.map (measurable_fst.comp measurable_snd).aemeasurable
abbrev gated (ρ : ProbabilityMeasure (Root Ω H₀ X V)) (T : Set H₀) := ρ.toMeasure.restrict {z | z.2.1 ∈ T}

variable [StandardBorelSpace Ω] [AddAction Plane Ω]
  {P : ProbabilityMeasure Ω} {O : Ordinary29.OrdinaryModel (AddMonoidHom.id Plane) P.toMeasure}
  {A : Fin 4 → Type*} [∀ j, MeasurableSpace (A j)] [∀ j, TopologicalSpace (A j)] [∀ j, BorelSpace (A j)]
  [∀ j, CompactSpace (A j)] [∀ j, MetrizableSpace (A j)] [∀ j, Nonempty (A j)]
  [TopologicalSpace V] [BorelSpace V] [CompactSpace V] [MetrizableSpace V] [Nonempty V]
  {m : ∀ j, C(A j,ℝ)} (L : ∀ j, Lane O j (m j)) {c : ℝ≥0}

abbrev counted (y : X → Plane) (ρ : ProbabilityMeasure (Root Ω (H A V c) X V)) (i j : Fin 4) :=
  PairAperture.actual (gated ρ success) (fun z => z.2.1) (fun z => y z.2.2.1)
    (fun z => (L i).names z.1 z.2.2.2) (fun z => (L j).names z.1 z.2.2.2) (m i) (m j)

structure Raw (y : X → Plane) (s : Measure Plane) (dom : Set Plane)
    (ρ : ProbabilityMeasure (Root Ω (H A V c) X V)) (ν : ∀ j, FiniteMeasure (A j))
    (energy : ∀ j, Z (A j) V →ᵇ ℝ) (test : Θ → ∀ j, Z (A j) V →ᵇ ℝ) : Prop where
  tests : ∀ᵐ h ∂(law ρ).toMeasure, h.1 = true →
    (∀ j, (unary j h).map (unmark j) = (ν j).prod (⟨volume.restrict (Icc (-1:ℝ) 1), inferInstance⟩ : FiniteMeasure ℝ)) ∧
      FrozenIdent.total unary energy h = 1 ∧ ∀ θ, FrozenIdent.total unary (test θ) h = 0
  pairs : ∀ i j (sep : ∀ a b, m i a ≠ m j b), (∫⁻ x, unitCount (L i) (L j) x ∂P.toMeasure) ≠ ∞ →
    volume dom • counted L y ρ i j = (joint ((law ρ).toFiniteMeasure.restrict success)
      (crossings (ambient i) (ambient j) (m i) (m j) sep)).toMeasure.restrict (aperture dom)
  passive : MeasurePreserving (fun z : Root Ω (H A V c) X V => (z.2.1,y z.2.2.1))
    (gated ρ success) ((((law ρ).toFiniteMeasure.restrict success).toMeasure).prod s)

end Erdos101.PhysicalInput26
