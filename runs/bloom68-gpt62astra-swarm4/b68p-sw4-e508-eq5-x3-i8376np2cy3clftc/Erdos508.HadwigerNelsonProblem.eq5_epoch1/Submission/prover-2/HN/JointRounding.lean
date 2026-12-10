import Mathlib

/-! # Rounding by the first strictly positive propensity

For jointly measurable propensities, both the a.e. cover and the a.e. edge condition
can be imposed on the *same* section. No exceptional set is intersected over all sites.
-/

open MeasureTheory Set Filter

noncomputable section
namespace HNFormal.O5

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- The Borel classes are disjoint everywhere, cover a.e., and have no same-class
edge a.e. for the joint law of the site and the step. -/
structure Rounded (σ : Measure ℂ) (B : Fin k → Set ℂ) : Prop where
  meas : ∀ i, MeasurableSet (B i)
  disj : Pairwise fun i j ↦ Disjoint (B i) (B j)
  cover : ∀ᵐ x ∂(volume : Measure ℂ), ∃ i, x ∈ B i
  edge : ∀ i, ∀ᵐ z ∂(volume.prod σ : Measure (ℂ × ℂ)), ¬(z.1 ∈ B i ∧ z.1 + z.2 ∈ B i)

namespace Rounded
variable {σ : Measure ℂ} [SFinite σ] {B : Fin k → Set ℂ} (h : Rounded σ B)
include h

lemma area_first (i : Fin k) : ∀ᵐ x ∂(volume : Measure ℂ), ∀ᵐ u ∂σ,
    ¬(x ∈ B i ∧ x + u ∈ B i) := Measure.ae_ae_of_ae_prod (h.edge i)

lemma step_first (i : Fin k) : ∀ᵐ u ∂σ, ∀ᵐ x ∂(volume : Measure ℂ),
    ¬(x ∈ B i ∧ x + u ∈ B i) := by
  refine (Measure.ae_ae_comm (p := fun x u ↦ ¬(x ∈ B i ∧ x + u ∈ B i)) ?_).mp (h.area_first i)
  exact (((h.meas i).preimage measurable_fst).inter
    ((h.meas i).preimage (measurable_fst.add measurable_snd))).compl

omit [SFinite σ] in
lemma unique_ae : ∀ᵐ x ∂(volume : Measure ℂ), ∃! i, x ∈ B i := by
  filter_upwards [h.cover] with x hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hn
  exact Set.disjoint_left.1 (h.disj hn) hj hi

end Rounded

/-- Assign a site to its least index with strictly positive propensity, if any.
Sites with no such index are not assigned a label. -/
def positiveClass (f : Fin k → ℂ × Ω → ℝ) (ω : Ω) : Fin k → Set ℂ :=
  disjointed (fun i ↦ {x | 0 < f i (x, ω)})

omit [MeasurableSpace Ω] in
lemma positiveClass_subset (f : Fin k → ℂ × Ω → ℝ) (ω : Ω) (i : Fin k) :
    positiveClass f ω i ⊆ {x | 0 < f i (x, ω)} := disjointed_subset _ i

lemma measurableSet_positiveClass {f : Fin k → ℂ × Ω → ℝ} (hm : ∀ i, Measurable (f i))
    (ω : Ω) (i : Fin k) : MeasurableSet (positiveClass f ω i) := by
  have hA (j : Fin k) : MeasurableSet {x | 0 < f j (x, ω)} :=
    measurableSet_lt measurable_const ((hm j).comp measurable_prodMk_right)
  rw [positiveClass, disjointed_eq_inter_compl]
  exact (hA i).inter (.iInter fun j ↦ .iInter fun _ ↦ (hA j).compl)

/-- Fubini extraction: the rounded classes work for almost every sample, not merely one.
This step needs no topology, countability, or completeness assumption on `Ω`. -/
theorem ae_rounded_of_positive_sections [SFinite ν] (σ : Measure ℂ) [SFinite σ]
    {f : Fin k → ℂ × Ω → ℝ} (hm : ∀ i, Measurable (f i))
    (hcover : ∀ x, ∀ᵐ ω ∂ν, ∃ i, 0 < f i (x, ω))
    (hedge : ∀ i, ∀ᵐ z ∂(volume.prod σ : Measure (ℂ × ℂ)), ∀ᵐ ω ∂ν,
      ¬(0 < f i (z.1, ω) ∧ 0 < f i (z.1 + z.2, ω))) :
    ∀ᵐ ω ∂ν, Rounded σ (positiveClass f ω) := by
  have hc : ∀ᵐ ω ∂ν, ∀ᵐ x ∂(volume : Measure ℂ), ∃ i, 0 < f i (x, ω) := by
    apply (Measure.ae_ae_comm (p := fun x ω ↦ ∃ i, 0 < f i (x, ω)) ?_).mp (ae_of_all _ hcover)
    rw [ofPred_exists]
    exact .iUnion fun i ↦ measurableSet_lt measurable_const (hm i)
  have he (i : Fin k) : ∀ᵐ ω ∂ν, ∀ᵐ z ∂(volume.prod σ : Measure (ℂ × ℂ)),
      ¬(0 < f i (z.1, ω) ∧ 0 < f i (z.1 + z.2, ω)) := by
    apply (Measure.ae_ae_comm (p := fun (z : ℂ × ℂ) ω ↦
      ¬(0 < f i (z.1, ω) ∧ 0 < f i (z.1 + z.2, ω))) ?_).mp (hedge i)
    have a : Measurable (fun q : (ℂ × ℂ) × Ω ↦ (q.1.1, q.2)) := by fun_prop
    have b : Measurable (fun q : (ℂ × ℂ) × Ω ↦ (q.1.1 + q.1.2, q.2)) := by fun_prop
    exact ((measurableSet_lt measurable_const ((hm i).comp a)).inter
      (measurableSet_lt measurable_const ((hm i).comp b))).compl
  filter_upwards [hc, ae_all_iff.mpr he] with ω hcov hfree
  refine ⟨measurableSet_positiveClass hm ω, disjoint_disjointed _, ?_, ?_⟩
  · filter_upwards [hcov] with x hx
    rw [← mem_iUnion, positiveClass, iUnion_disjointed]
    exact mem_iUnion.mpr hx
  · intro i
    filter_upwards [hfree i] with z hnot hboth
    exact hnot ⟨positiveClass_subset f ω i hboth.1, positiveClass_subset f ω i hboth.2⟩

end HNFormal.O5
