import Submission.HNWork.ReconstructSample
import Submission.HNWork.ReconstructDensity

/-!
# §5 reconstruction: from a stationary coloring law to Borel classes

`exists_borel_cover_of_stationary` needs a spectral split for just the `k`
one-site indicator vectors of the given law. `exists_borel_cover_of_chromaticNumber_le`
specializes a classification of finite rotation-invariant Borel measures using
the already proved stationarity and spectral symmetry of those indicators.

The output excludes **actual** unit pairs, including directions outside the
algebraic plane. In particular its unit incidence is empty before integrating.
-/
noncomputable section
open Set Function Filter MeasureTheory Topology
open scoped ENNReal ComplexOrder InnerProductSpace
namespace HNWork.Reconstruct
open HNWork.Stationary HNWork.Dual

variable {k : ℕ} {μ : ProbabilityMeasure (Coloring k)}

/-- Neither coefficient finiteness nor physical mass finiteness is additional
input to `Split`. -/
theorem finite_of_split_eq {ν ρ : Measure (X Ω)} [IsFiniteMeasure ν] {c : ℝ≥0∞}
    (h : ν = c • haar Ω + ρ) : c < ∞ ∧ IsFiniteMeasure ρ := by
  have hH : c • haar Ω ≤ ν := by rw [h]; exact Measure.le_add_right le_rfl
  have hρ : ρ ≤ ν := by rw [h]; exact Measure.le_add_left le_rfl
  refine ⟨?_, isFiniteMeasure_of_le ν hρ⟩
  simpa only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one] using
    (hH univ).trans_lt (measure_lt_top ν univ)

/-- The fields themselves also have exact orthogonality at every *real* unit
edge, by closedness. Sample selection only needs its countable algebraic part. -/
theorem exists_real_unit_field (hμ : IsStationary μ) (hs : SplitIndicators hμ) :
    ∃ p : Fin k → C(ℂ, ColorL2 μ), (∀ i x, 0 ≤ p i x) ∧ (∀ x, ∑ i, p i x = unitVector μ) ∧
      ∀ i (x u : ℂ), ‖u‖ = 1 → ⟪p i x, p i (x+u)⟫_ℂ = 0 := by
  obtain ⟨p,hp,h1,hu⟩ := exists_field hμ hs
  refine ⟨p,hp,h1,fun i x u h ↦ ?_⟩
  let D := range fun v : U ↦ ((v:Ω):ℂ)
  have hD : u ∈ closure D := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨v,hv⟩ := exists_unit_near u h hε; exact ⟨_,⟨v,rfl⟩,hv⟩
  have hc : IsClosed {z : ℂ | ⟪p i x, p i (x+z)⟫_ℂ = 0} := isClosed_eq (by fun_prop) continuous_const
  exact (closure_minimal (s := D) (range_subset_iff.mpr (hu i x)) hc) hD

/-- A conull proper partial coloring, with pairwise disjoint Borel fibers. -/
theorem exists_borel_partition_of_stationary (hμ : IsStationary μ) (hs : SplitIndicators hμ) :
    ∃ A : Fin k → Set ℂ, (∀ i, MeasurableSet (A i)) ∧ (∀ᵐ x ∂volume, ∃ i, x ∈ A i) ∧
      (∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1) ∧ Pairwise (Disjoint on A) := by
  obtain ⟨B,hm,hcov,hd⟩ := exists_sample hμ hs
  choose R hR _ hfull hunit using fun i ↦ density_refinement (hm i) (hd i)
  refine ⟨disjointed R, fun i ↦ ?_, ?_, fun i x hx y hy ↦
    hunit i x (disjointed_subset R i hx) y (disjointed_subset R i hy), disjoint_disjointed R⟩
  · rw [disjointed_eq_inter_compl]; exact (hR i).inter (MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ (hR j).compl)
  · filter_upwards [hcov,ae_all_iff.mpr hfull] with x hx h
    obtain ⟨i,hi⟩ := hx
    rw [← mem_iUnion, iUnion_disjointed]; exact mem_iUnion.mpr ⟨i,h i hi⟩

/-- The Borel-cover interface, under the one classification hypothesis on the
specific stationary spectra. -/
theorem exists_borel_cover_of_stationary (hμ : IsStationary μ) (hs : SplitIndicators hμ) :
    ∃ A : Fin k → Set ℂ, (∀ i, MeasurableSet (A i)) ∧ (∀ᵐ x ∂volume, ∃ i, x ∈ A i) ∧
      ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1 := by
  obtain ⟨A,hm,hcov,hproper,_⟩ := exists_borel_partition_of_stationary hμ hs
  exact ⟨A,hm,hcov,hproper⟩

/-- From the actual plane graph. This formulation needs classification only for
one-site color indicators of stationary laws on the indicated finite palette. -/
theorem exists_borel_cover_of_chromaticNumber_le_of_indicators
    (hc : ∀ (η : ProbabilityMeasure (Coloring k)) (hη : IsStationary η), SplitIndicators hη)
    (h : (SimpleGraph.UnitDistancePlaneGraph univ).chromaticNumber ≤ k) :
    ∃ A : Fin k → Set ℂ, (∀ i, MeasurableSet (A i)) ∧ (∀ᵐ x ∂volume, ∃ i, x ∈ A i) ∧
      ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1 := by
  obtain ⟨η,hη⟩ := exists_stationary_of_chromaticNumber_le h
  exact exists_borel_cover_of_stationary hη (hc η hη)

/-- Alternate public entry point accepting the finite, rotation-invariant
measure classification. No regularity assumption on any coloring. -/
theorem exists_borel_cover_of_chromaticNumber_le (hc : SpectralClassification)
    (h : (SimpleGraph.UnitDistancePlaneGraph univ).chromaticNumber ≤ k) :
    ∃ A : Fin k → Set ℂ, (∀ i, MeasurableSet (A i)) ∧ (∀ᵐ x ∂volume, ∃ i, x ∈ A i) ∧
      ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1 :=
  exists_borel_cover_of_chromaticNumber_le_of_indicators (fun _ hη ↦ hc.indicators hη) h

/-- Each actual unit translation has zero intersection volume. -/
theorem unit_overlap_zero {A : Set ℂ} (hp : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1)
    (u : ℂ) (hu : ‖u‖ = 1) : volume (A ∩ (fun x ↦ x+u) ⁻¹' A) = 0 := by
  suffices A ∩ (fun x ↦ x+u) ⁻¹' A = ∅ by simp [this]
  apply eq_empty_iff_forall_notMem.mpr; intro x hx
  exact hp x hx.1 (x+u) hx.2 (by simpa [dist_eq_norm] using hu)

/-- In particular the `dx × circle-arclength` assertion holds. Angles are in
radians; taking `σ = volume.restrict (Ico 0 (2*Real.pi))` is ordinary arc length. -/
theorem unit_incidence_zero {A : Set ℂ} (hp : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) (σ : Measure ℝ) :
    (volume.prod σ) {z : ℂ × ℝ | z.1 ∈ A ∧ z.1 + (Circle.exp z.2 : ℂ) ∈ A} = 0 := by
  suffices {z : ℂ × ℝ | z.1 ∈ A ∧ z.1 + (Circle.exp z.2 : ℂ) ∈ A} = ∅ by rw [this, measure_empty]
  apply eq_empty_iff_forall_notMem.mpr; intro z hz
  exact hp _ hz.1 _ hz.2 (by simp [dist_eq_norm])

end HNWork.Reconstruct
