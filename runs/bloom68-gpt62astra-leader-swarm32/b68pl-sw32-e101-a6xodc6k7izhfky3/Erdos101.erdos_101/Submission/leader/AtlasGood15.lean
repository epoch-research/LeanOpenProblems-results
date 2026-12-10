import Submission.AtlasDisk15
import Submission.RerootView23

/-! # The cofinite standard-frame gap at a stationary chart

Use the retained web of each nonempty sample.  Its parameters, event type, row names,
and enumeration may all depend on the sample; no selection of any of them is required
to be measurable.  The standard-frame goodness uses the original four occurrences at
all integer-radius Euclidean lattice disks. -/
namespace Erdos101.AtlasGood15
open Filter MeasureTheory Matrix IsDedekindDomain
open Seed.Ordinal AtlasOccurrence23 AtlasRoot15 SquareErgodic15
noncomputable section
universe u v
abbrev Z := AtlasDisk15.Z
variable {K Ω : Type*} [Field K] {d : ℕ}

set_option linter.checkUnivs false in
/-- A samplewise interpretation of the *retained* web, not a web whose support merely
contains the hot sites.  Ephemeral row names need only agree projectively, and only when
referring to the two present occurrences of one and the same label. -/
structure Realization (H : Z → Prop) (q : Z × Fin 4 → Fin d → K) where
  Label : Type u
  Event : Type v
  web : Web Label Event
  site : Event ↪ Z
  row : (e : Event) → Fin 4 ≃ ↥(web.rows e)
  pos : ∀ e, web.pos e = AtlasDisk15.point (site e)
  hot : Set.range site = {z | H z}
  params : web.Params
  tails : web.Tails params.ε
  linear : Seed.PairLinear (fun l e ↦ l ∈ web.rows e)
  projective : ∀ e f s t, (row e s).val = (row f t).val → ∃ c : K, c ≠ 0 ∧ q (site e,s) = c • q (site f,t)

variable {Lab : Ω → Type*} (C : SpatialPath15.Model Ω K (Fin 4) Lab d)
variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K] [NeZero d]

/-- The precise fixed-sample input/output join: positive occurrence mass,
genuine WGP, and cofinally prime-uniform mixed rarity on disks imply standard
frame goodness at cofinitely many finite places for the same occurrence ray. -/
theorem Realization.good (ω : Ω) (D : Realization (C.hot ω) (AtlasDisk15.rays C ω))
    (hn : ∀ z, C.hot ω z → ∀ i, vector C ω z i ≠ 0)
    (h : AtlasDisk15.Inputs C R ω RerootGap30.disk (1+D.params.η)) :
    ∀ᶠ p : HeightOneSpectrum R in cofinite,
      RerootGap30.Good (RerootGap30.ofHot (C.hot ω) (vector C ω)) (p.valuation K) 1 := by
  let X := RerootView23.diskView D.web D.site D.pos
  have he : X.hot = {z | C.hot ω z} := D.hot
  have hoe : X.occHot = AtlasDisk15.occHot C ω :=
    congrArg (fun H : Set Z => (Prod.fst ⁻¹' H : Set (Z × Fin 4))) he
  have hne (e s) : AtlasDisk15.rays C ω (D.site e,s) ≠ 0 :=
    hn _ (by change D.site e ∈ {z | C.hot ω z}; rw [←D.hot]; exact Set.mem_range_self _) s
  have hg := View.connected_good D.web D.site D.row X (AtlasDisk15.rays C ω) R D.params D.tails D.linear D.projective hne
    (by rw [hoe]; exact h.positive) (by rw [hoe]; exact h.wgp) (by rw [hoe]; exact h.rare)
  have H := RerootView23.cofinite_good_one X rfl (AtlasDisk15.rays C ω) R hg
  rw [he] at H
  exact H

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- Use every sample's own web and radius base after the stationary atlas estimates. -/
theorem good_of_ready
    (hr : ∀ᵐ ω ∂μ, (∃ e, C.hot ω e) → ∀ W : ℝ → Finset Z, AtlasDisk15.Disks W →
      ∀ b > (1:ℝ), AtlasDisk15.Inputs C R ω W b)
    (hn : ∀ᵐ ω ∂μ, ∀ z, C.hot ω z → ∀ i, vector C ω z i ≠ 0)
    (hw : ∀ᵐ ω ∂μ, (∃ e, C.hot ω e) → Nonempty (Realization.{u,v} (C.hot ω) (AtlasDisk15.rays C ω))) :
    ∀ᵐ ω ∂μ, (∃ e, C.hot ω e) → ∀ᶠ p : HeightOneSpectrum R in cofinite,
      RerootGap30.Good (RerootGap30.ofHot (C.hot ω) (vector C ω)) (p.valuation K) 1 := by
  filter_upwards [hr,hn,hw] with ω hr hn hw hh
  obtain ⟨D⟩ := hw hh
  exact D.good C R ω hn (hr hh _ (.of_norm _ RerootView23.mem_disk_iff) _ (by linarith [D.params.ηpos]))

/-- Directly for a relatively stationary chart.  The realization and all its
field-independent names are chosen pathwise, with exact hot support. -/
theorem stationary_good [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K] [IsProbabilityMeasure μ]
    (A : ZAction μ) (hh : ∀ z, Measurable (fun ω ↦ C.hot ω z))
    (hq : ∀ x i, Measurable (fun ω ↦ vector C ω x i))
    (ht : ∀ g, ∀ᵐ ω ∂μ, Nonempty (Rechart C g ω (A.run g ω)))
    (hn : ∀ᵐ ω ∂μ, ∀ z, C.hot ω z → ∀ i, vector C ω z i ≠ 0)
    (hp : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ S : Submodule K (Fin d → K), S ≠ ⊤ →
      ((C.web ω).incidence (C.q ω) S (C.patch ω n):ℝ) ≤ ε*(n:ℝ)^2)
    (hw : ∀ᵐ ω ∂μ, (∃ e, C.hot ω e) → Nonempty (Realization.{u,v} (C.hot ω) (AtlasDisk15.rays C ω))) :
    ∀ᵐ ω ∂μ, (∃ e, C.hot ω e) → ∀ᶠ p : HeightOneSpectrum R in cofinite,
      RerootGap30.Good (RerootGap30.ofHot (C.hot ω) (vector C ω)) (p.valuation K) 1 :=
  good_of_ready C R (AtlasDisk15.ready C R A hh hq ht hn hp) hn hw

end
end Erdos101.AtlasGood15
