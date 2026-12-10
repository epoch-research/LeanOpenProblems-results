import Mathlib
import Submission.HN.O0Averaging

/-! # Invariant laws for two successive commuting families

On a compact Borel space whose finite measures are Hausdorff in the weak topology,
a commuting family `T` which is normalized by a second commuting family `R` has
a probability law invariant under both. No group structure is needed in this lemma.
-/

open Set Function MeasureTheory
open scoped NNReal Topology

namespace HNFormal.O0

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Continuous pushforward on the cone of finite measures. -/
noncomputable abbrev push (f : C(X, X)) : FiniteMeasure X →L[ℝ≥0] FiniteMeasure X :=
  FiniteMeasure.mapCLM f.continuous

lemma push_exchange (a b c d : C(X, X)) (h : ∀ x, a (b x) = c (d x)) (μ : FiniteMeasure X) :
    push a (push b μ) = push c (push d μ) := by
  apply FiniteMeasure.toMeasure_injective
  change ((μ : Measure X).map b).map a = ((μ : Measure X).map d).map c
  rw [Measure.map_map a.continuous.measurable b.continuous.measurable,
    Measure.map_map c.continuous.measurable d.continuous.measurable]
  exact congrArg (fun f : X → X ↦ (μ : Measure X).map f) (funext h)

/-- The unit-mass slice of the finite-measure cone. -/
abbrev laws (X : Type*) [MeasurableSpace X] : Set (FiniteMeasure X) :=
  range (ProbabilityMeasure.toFiniteMeasure : ProbabilityMeasure X → FiniteMeasure X)

omit [TopologicalSpace X] [BorelSpace X] in
lemma convex_laws : Convex ℝ≥0 (laws X) := by
  rw [laws, ProbabilityMeasure.range_toFiniteMeasure]
  intro μ hμ ν hν a b _ _ hab
  change μ univ = 1 at hμ
  change ν univ = 1 at hν
  change (a • μ + b • ν) univ = 1
  simpa [FiniteMeasure.coeFn_add, hμ, hν, smul_eq_mul] using hab

lemma push_laws (f : C(X, X)) : MapsTo (push f) (laws X) (laws X) := by
  rintro _ ⟨μ, rfl⟩
  exact ⟨μ.map f.continuous.measurable.aemeasurable, rfl⟩

section Compact
variable [CompactSpace X] [T2Space X] [HasOuterApproxClosed X]

omit [HasOuterApproxClosed X] in
/-- This compactness uses the Prokhorov compact-space instance for `ProbabilityMeasure X`. -/
lemma isCompact_laws : IsCompact (laws X) :=
  isCompact_range ProbabilityMeasure.toFiniteMeasure_continuous

/-- Two-stage averaging. The last input says that `T a ∘ R b = R b ∘ T c`
for some `c`; in particular `R b` preserves the set of `T`-invariant laws. -/
theorem exists_invariant_probability_of_normalizes {ι κ : Type*} (x₀ : X)
    (T : ι → C(X, X)) (R : κ → C(X, X))
    (hT : ∀ a a', Function.Commute (T a) (T a'))
    (hR : ∀ b b', Function.Commute (R b) (R b'))
    (hN : ∀ a b, ∃ c, ∀ x, T a (R b x) = R b (T c x)) :
    ∃ μ : ProbabilityMeasure X, (∀ a, MeasurePreserving (T a) (μ : Measure X) μ) ∧
      (∀ b, MeasurePreserving (R b) (μ : Measure X) μ) := by
  let S := laws X
  let t (a : ι) := {μ : FiniteMeasure X | push (T a) μ = μ}
  have closed (a : ι) : IsClosed (t a) := isClosed_eq (push (T a)).continuous continuous_id
  have nonempty : S.Nonempty := ⟨_, (⟨Measure.dirac x₀, inferInstance⟩ : ProbabilityMeasure X), rfl⟩
  obtain ⟨μ₀, hμ₀, hfix⟩ := exists_common_fixed_of_compact_convex
    isCompact_laws convex_laws nonempty (fun a ↦ push (T a)) (fun a ↦ push_laws _)
    (fun a a' ↦ push_exchange _ _ _ _ (hT a a'))
  let S' := S ∩ ⋂ a, t a
  have hn : S'.Nonempty := ⟨μ₀, hμ₀, mem_iInter.mpr hfix⟩
  have hmaps (b : κ) : MapsTo (push (R b)) S' S' := by
    intro μ hμ
    refine ⟨push_laws _ hμ.1, mem_iInter.mpr fun a ↦ ?_⟩
    obtain ⟨c, hc⟩ := hN a b
    have hcμ : push (T c) μ = μ := mem_iInter.mp hμ.2 c
    exact (push_exchange _ _ _ _ hc μ).trans (congrArg (push (R b)) hcμ)
  obtain ⟨μ, hμ, hRμ⟩ := exists_common_fixed_of_compact_convex
    (isCompact_laws.inter_right (isClosed_iInter closed))
    (convex_laws.inter (convex_iInter fun a ↦ convex_fixed (push (T a)))) hn
    (fun b ↦ push (R b)) hmaps (fun b b' ↦ push_exchange _ _ _ _ (hR b b'))
  obtain ⟨⟨ν, he⟩, ht⟩ := hμ
  subst μ
  refine ⟨ν, fun a ↦ ⟨(T a).continuous.measurable, ?_⟩, fun b ↦ ⟨(R b).continuous.measurable, ?_⟩⟩
  · exact congrArg FiniteMeasure.toMeasure (mem_iInter.mp ht a : push (T a) _ = _)
  · exact congrArg FiniteMeasure.toMeasure (hRμ b)

end Compact
end HNFormal.O0
