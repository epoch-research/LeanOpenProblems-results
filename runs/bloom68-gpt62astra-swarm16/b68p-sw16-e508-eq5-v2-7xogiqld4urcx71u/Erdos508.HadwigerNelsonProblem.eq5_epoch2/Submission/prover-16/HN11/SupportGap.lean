import Mathlib
import Submission.HN12.QuadCenters

/-!
# A support gap from an almost-everywhere hole

A continuous image of a support point cannot enter an open set avoided almost
surely by the image. For a sum of two independent circle directions this gives
`r ≤ ‖(a : ℂ) + (b : ℂ)‖` on the entire product of the supports.

The circle lemmas work with any σ-algebra containing the opens. Clients can use
`open scoped HN11.C4` to equip `Circle` with its Borel σ-algebra.
-/

noncomputable section

namespace HN11.C4

open Set Filter Metric MeasureTheory
open scoped Topology

section Product

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]

/-- Every neighborhood of a pair of support points contains a rectangle of positive mass. -/
theorem prod_support_subset : μ.support ×ˢ ν.support ⊆ (μ.prod ν).support := by
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  apply (Measure.mem_support_iff_forall _).2
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
  apply lt_of_lt_of_le _ (measure_mono hUV)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos_iff.2
    ⟨(Measure.mem_support_iff_forall a).1 ha U hU, (Measure.mem_support_iff_forall b).1 hb V hV⟩

/-- Product support is exactly the product of the supports; only the right factor
needs to be s-finite. No compatibility between the topologies and σ-algebras is needed. -/
theorem support_prod : (μ.prod ν).support = μ.support ×ˢ ν.support := by
  refine Subset.antisymm ?_ prod_support_subset
  rintro ⟨a, b⟩ hp
  have h := (Measure.mem_support_iff_forall (a, b)).1 hp
  constructor
  · apply (Measure.mem_support_iff_forall a).2
    intro U hU
    have hpos := h _ (prod_mem_nhds hU (univ_mem (f := 𝓝 b)))
    rw [Measure.prod_prod] at hpos
    exact (ENNReal.mul_pos_iff.1 hpos).1
  · apply (Measure.mem_support_iff_forall b).2
    intro V hV
    have hpos := h _ (prod_mem_nhds (univ_mem (f := 𝓝 a)) hV)
    rw [Measure.prod_prod] at hpos
    exact (ENNReal.mul_pos_iff.1 hpos).2

end Product

/-- If `c ∘ S` takes one hue almost surely and that hue is almost surely absent
from an open set `U`, then no support point maps into `U`. Absolute continuity
is needed on the image measure; no measurability of `c` is needed. -/
theorem support_avoids_open_hole {X Y K : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ρ : Measure Y}
    {S : X → Y} (hS : Continuous S) (hm : AEMeasurable S μ) {U : Set Y} (hU : IsOpen U)
    {c : Y → K} {hue : K} (hcolor : ∀ᵐ p ∂μ, c (S p) = hue)
    (hhole : ∀ᵐ y ∂ρ, y ∈ U → c y ≠ hue) (hac : μ.map S ≪ ρ) :
    μ.support ⊆ S ⁻¹' Uᶜ := by
  apply Measure.support_subset_of_isClosed (hU.isClosed_compl.preimage hS)
  filter_upwards [hcolor, ae_of_ae_map hm (hac.ae_le hhole)] with p hp hy
  exact fun hmem => hy hmem hp

section Sum

variable {X Y : Type*}

/-- Add the two parameterized displacements, based at `x`. -/
def sumAt (x : ℂ) (q : X → ℂ) (t : Y → ℂ) (p : X × Y) : ℂ :=
  x + q p.1 + t p.2

theorem continuous_sumAt [TopologicalSpace X] [TopologicalSpace Y] (x : ℂ)
    {q : X → ℂ} {t : Y → ℂ} (hq : Continuous q) (ht : Continuous t) :
    Continuous (sumAt x q t) :=
  (continuous_const.add (hq.comp continuous_fst)).add (ht.comp continuous_snd)

theorem measurable_sumAt [MeasurableSpace X] [MeasurableSpace Y] (x : ℂ)
    {q : X → ℂ} {t : Y → ℂ} (hq : Measurable q) (ht : Measurable t) :
    Measurable (sumAt x q t) :=
  (measurable_const.add (hq.comp measurable_fst)).add (ht.comp measurable_snd)

variable [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
  [OpensMeasurableSpace X] [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
  {q : X → ℂ} {t : Y → ℂ} {x : ℂ} {r : ℝ} {K : Type*} {c : ℂ → K} {hue : K}

/-- A Lebesgue-a.e. hole yields a pointwise lower bound for two independent,
continuously parameterized displacements. -/
theorem support_sum_gap (hq : Continuous q) (ht : Continuous t)
    (hcolor : ∀ᵐ p ∂μ.prod ν, c (sumAt x q t p) = hue)
    (hhole : ∀ᵐ y ∂volume, y ∈ ball x r → c y ≠ hue)
    (hac : (μ.prod ν).map (sumAt x q t) ≪ volume) :
    ∀ a ∈ μ.support, ∀ b ∈ ν.support, r ≤ ‖q a + t b‖ := by
  intro a ha b hb
  have hp : (a, b) ∈ (μ.prod ν).support := prod_support_subset ⟨ha, hb⟩
  have hnot : sumAt x q t (a, b) ∉ ball x r :=
    support_avoids_open_hole (continuous_sumAt x hq ht)
      (measurable_sumAt x hq.measurable ht.measurable).aemeasurable isOpen_ball hcolor hhole hac hp
  simpa only [mem_ball, not_lt, sumAt, add_assoc, dist_self_add_left] using hnot

/-- Restrict the two parameters to measurable sets. Both the conditional color law
and absolute continuity are assumptions on the *unrestricted* product. -/
theorem support_sum_gap_restrict [SFinite μ] (hq : Continuous q) (ht : Continuous t)
    {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hcolor : ∀ᵐ p ∂μ.prod ν, p.1 ∈ A → p.2 ∈ B → c (sumAt x q t p) = hue)
    (hhole : ∀ᵐ y ∂volume, y ∈ ball x r → c y ≠ hue)
    (hac : (μ.prod ν).map (sumAt x q t) ≪ volume) :
    ∀ a ∈ (μ.restrict A).support, ∀ b ∈ (ν.restrict B).support, r ≤ ‖q a + t b‖ := by
  apply support_sum_gap hq ht ?_ hhole ?_
  · rw [Measure.prod_restrict, ae_restrict_iff' (hA.prod hB)]
    exact hcolor.mono fun p hp hAB => hp hAB.1 hAB.2
  · rw [Measure.prod_restrict]
    exact (Measure.restrict_le_self.absolutelyContinuous.map
      (measurable_sumAt x hq.measurable ht.measurable)).trans hac

end Sum

section OnCircle

/-- The map `(a,b) ↦ x + (a : ℂ) + (b : ℂ)` on Mathlib's multiplicative circle. -/
abbrev circleSum (x : ℂ) : Circle × Circle → ℂ :=
  sumAt x (fun a : Circle => (a : ℂ)) (fun b : Circle => (b : ℂ))

private theorem continuous_circle_coe : Continuous (fun a : Circle => (a : ℂ)) :=
  continuous_subtype_val

variable [MeasurableSpace Circle]
  {μ ν ω : Measure Circle} {x : ℂ} {r : ℝ} {K : Type*} {c : ℂ → K} {hue : K}

private theorem neg_notMem_of_gap (hr : 0 < r)
    (gap : ∀ a ∈ μ.support, ∀ b ∈ ν.support, r ≤ ‖(a : ℂ) + (b : ℂ)‖) :
    ∀ a ∈ μ.support, -a ∉ ν.support := by
  intro a ha hb
  exact hr.not_ge (by simpa using gap a ha (-a) hb)

variable [OpensMeasurableSpace Circle]

/-- The quantitative C4 support gap for arbitrary finite circle measures (in fact
only `ν` needs to be s-finite). -/
theorem circle_support_gap [SFinite ν]
    (hcolor : ∀ᵐ p ∂μ.prod ν, c (circleSum x p) = hue)
    (hhole : ∀ᵐ y ∂volume, y ∈ ball x r → c y ≠ hue)
    (hac : (μ.prod ν).map (circleSum x) ≪ volume) :
    ∀ a ∈ μ.support, ∀ b ∈ ν.support, r ≤ ‖(a : ℂ) + (b : ℂ)‖ :=
  support_sum_gap continuous_circle_coe continuous_circle_coe hcolor hhole hac

/-- A positive-radius hole excludes the antipodal direction from the second support. -/
theorem circle_neg_notMem_support [SFinite ν] (hr : 0 < r)
    (hcolor : ∀ᵐ p ∂μ.prod ν, c (circleSum x p) = hue)
    (hhole : ∀ᵐ y ∂volume, y ∈ ball x r → c y ≠ hue)
    (hac : (μ.prod ν).map (circleSum x) ≪ volume) :
    ∀ a ∈ μ.support, -a ∉ ν.support :=
  neg_notMem_of_gap hr (circle_support_gap hcolor hhole hac)

/-- The quantitative gap for restrictions of a common circle measure, e.g. Haar measure. -/
theorem circle_support_gap_restrict [SFinite ω] {A B : Set Circle}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hcolor : ∀ᵐ p ∂ω.prod ω, p.1 ∈ A → p.2 ∈ B → c (circleSum x p) = hue)
    (hhole : ∀ᵐ y ∂volume, y ∈ ball x r → c y ≠ hue)
    (hac : (ω.prod ω).map (circleSum x) ≪ volume) :
    ∀ a ∈ (ω.restrict A).support, ∀ b ∈ (ω.restrict B).support, r ≤ ‖(a : ℂ) + (b : ℂ)‖ :=
  support_sum_gap_restrict continuous_circle_coe continuous_circle_coe hA hB hcolor hhole hac

/-- The C4 antipode conclusion for `ω.restrict A` and `ω.restrict B`, with both
the color law and absolute continuity given on `ω.prod ω`. -/
theorem circle_neg_notMem_support_restrict [SFinite ω] {A B : Set Circle} (hr : 0 < r)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hcolor : ∀ᵐ p ∂ω.prod ω, p.1 ∈ A → p.2 ∈ B → c (circleSum x p) = hue)
    (hhole : ∀ᵐ y ∂volume, y ∈ ball x r → c y ≠ hue)
    (hac : (ω.prod ω).map (circleSum x) ≪ volume) :
    ∀ a ∈ (ω.restrict A).support, -a ∉ (ω.restrict B).support :=
  neg_notMem_of_gap hr (circle_support_gap_restrict hA hB hcolor hhole hac)

end OnCircle

section RealAngle

/-- The same translated sum in real angles, without choosing a fundamental interval. -/
abbrev angleSum (x : ℂ) : ℝ × ℝ → ℂ :=
  sumAt x (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
    (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))

private theorem continuous_angle_direction :
    Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop

variable {μ ν : Measure ℝ} [SFinite ν] {x : ℂ} {r : ℝ} {K : Type*} {c : ℂ → K} {hue : K}

/-- Quantitative support gap for two independent real angles. -/
theorem angle_support_gap
    (hcolor : ∀ᵐ p ∂μ.prod ν, c (angleSum x p) = hue)
    (hhole : ∀ᵐ y ∂volume, y ∈ ball x r → c y ≠ hue)
    (hac : (μ.prod ν).map (angleSum x) ≪ volume) :
    ∀ θ ∈ μ.support, ∀ s ∈ ν.support,
      r ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp ((s : ℂ) * Complex.I)‖ :=
  support_sum_gap continuous_angle_direction continuous_angle_direction hcolor hhole hac

/-- Real-angle version with the color law localized to a measurable rectangle. -/
theorem angle_support_gap_restrict [SFinite μ] {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hcolor : ∀ᵐ p ∂μ.prod ν, p.1 ∈ A → p.2 ∈ B → c (angleSum x p) = hue)
    (hhole : ∀ᵐ y ∂volume, y ∈ ball x r → c y ≠ hue)
    (hac : (μ.prod ν).map (angleSum x) ≪ volume) :
    ∀ θ ∈ (μ.restrict A).support, ∀ s ∈ (ν.restrict B).support,
      r ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp ((s : ℂ) * Complex.I)‖ :=
  support_sum_gap_restrict continuous_angle_direction continuous_angle_direction
    hA hB hcolor hhole hac

end RealAngle

/-- Optional canonical σ-algebra for clients: `open scoped HN11.C4`. -/
scoped instance circleMeasurableSpace : MeasurableSpace Circle := borel Circle

scoped instance circleBorelSpace : BorelSpace Circle := ⟨rfl⟩

end HN11.C4
