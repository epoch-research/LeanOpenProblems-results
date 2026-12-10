import Mathlib

/-! # Measure-preserving pullbacks and color coordinates in a real Hilbert space -/
noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace ENNReal
namespace HN
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Pull an L² function back through a measure-preserving automorphism. -/
def pullL2 {s t : Ω → Ω} (hs : MeasurePreserving s μ μ) (ht : MeasurePreserving t μ μ)
    (hst : Function.LeftInverse t s) : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ s hs) <| by
    intro f
    refine ⟨Lp.compMeasurePreserving t ht f, ?_⟩
    change Lp.compMeasurePreserving s hs (Lp.compMeasurePreserving t ht f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    exact Lp.ext ((Lp.coeFn_compMeasurePreserving f (ht.comp hs)).trans <|
      Eventually.of_forall fun x => congrArg f (hst x))

lemma pullL2_apply {s t : Ω → Ω} (hs : MeasurePreserving s μ μ) (ht : MeasurePreserving t μ μ)
    (hst : Function.LeftInverse t s) (f : Lp ℝ 2 μ) :
    pullL2 hs ht hst f = Lp.compMeasurePreserving s hs f := rfl

lemma coeFn_pullL2 {s t : Ω → Ω} (hs : MeasurePreserving s μ μ) (ht : MeasurePreserving t μ μ)
    (hst : Function.LeftInverse t s) (f : Lp ℝ 2 μ) :
    ⇑(pullL2 hs ht hst f) =ᵐ[μ] f ∘ s := Lp.coeFn_compMeasurePreserving f hs

lemma pullL2_posPart {s t : Ω → Ω} (hs : MeasurePreserving s μ μ) (ht : MeasurePreserving t μ μ)
    (hst : Function.LeftInverse t s) (f : Lp ℝ 2 μ) :
    pullL2 hs ht hst (Lp.posPart f) = Lp.posPart (pullL2 hs ht hst f) := by
  apply Lp.ext
  filter_upwards [coeFn_pullL2 hs ht hst (Lp.posPart f),
    hs.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_posPart f),
    Lp.coeFn_posPart (pullL2 hs ht hst f), coeFn_pullL2 hs ht hst f] with x h₁ h₂ h₃ h₄
  simpa only [Function.comp_apply] using h₁.trans (h₂.trans (h₃.trans (congrArg (max · 0) h₄)).symm)

lemma pullL2_const [IsFiniteMeasure μ] {s t : Ω → Ω} (hs : MeasurePreserving s μ μ)
    (ht : MeasurePreserving t μ μ) (hst : Function.LeftInverse t s) (q : ℝ) :
    pullL2 hs ht hst (Lp.const 2 μ q) = Lp.const 2 μ q := by
  apply Lp.ext
  exact (coeFn_pullL2 hs ht hst _).trans
    ((hs.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 μ q)).trans (Lp.coeFn_const 2 μ q).symm)

section Color
variable [IsFiniteMeasure μ] {k : ℕ}
/-- Indicator of a color coordinate in an invariant probability space. -/
def colorL2 {c : Ω → Fin k} (hc : Measurable c) (i : Fin k) : Lp ℝ 2 μ :=
  indicatorConstLp 2 (hc (measurableSet_singleton i)) (measure_ne_top _ _) 1

lemma coeFn_colorL2 {c : Ω → Fin k} (hc : Measurable c) (i : Fin k) :
    ⇑(colorL2 (μ := μ) hc i) =ᵐ[μ] fun x => if c x = i then 1 else 0 := by
  exact (indicatorConstLp_coeFn (p := 2) (hs := hc (measurableSet_singleton i)) (c := (1 : ℝ))
    (hμs := measure_ne_top μ _)).trans (Eventually.of_forall fun x => by simp [Set.indicator])

lemma colorL2_sum {c : Ω → Fin k} (hc : Measurable c) :
    ∑ i, colorL2 (μ := μ) hc i = Lp.const 2 μ (1 : ℝ) := by
  apply Lp.ext
  have h := ae_all_iff.2 (fun i : Fin k => coeFn_colorL2 (μ := μ) hc i)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (colorL2 (μ := μ) hc), h,
    Lp.coeFn_const (p := 2) (μ := μ) (c := (1 : ℝ))] with x hx hcx hc1
  simp only [hx, hc1, Function.const_apply, Finset.sum_apply]
  simp [hcx]

lemma colorL2_nonneg {c : Ω → Fin k} (hc : Measurable c) (i : Fin k) :
    0 ≤ colorL2 (μ := μ) hc i := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [coeFn_colorL2 (μ := μ) hc i, Lp.coeFn_zero ℝ 2 μ] with x hx hz
  simp only [hx,hz,Pi.zero_apply]
  positivity

lemma pullL2_colorL2 {c d : Ω → Fin k} (hc : Measurable c) (hd : Measurable d)
    {s t : Ω → Ω} (hs : MeasurePreserving s μ μ) (ht : MeasurePreserving t μ μ)
    (hst : Function.LeftInverse t s) (he : ∀ x, c (s x) = d x) (i : Fin k) :
    pullL2 hs ht hst (colorL2 hc i) = colorL2 hd i := by
  apply Lp.ext
  filter_upwards [coeFn_pullL2 hs ht hst (colorL2 hc i),
    hs.quasiMeasurePreserving.ae_eq_comp (coeFn_colorL2 (μ := μ) hc i),
    coeFn_colorL2 (μ := μ) hd i] with x h₁ h₂ h₃
  simpa [Function.comp_apply, he] using (h₁.trans h₂).trans (by simpa [Function.comp_apply,he] using h₃.symm)

lemma inner_colorL2_zero_of_ne {c d : Ω → Fin k} (hc : Measurable c) (hd : Measurable d)
    (hne : ∀ x, c x ≠ d x) (i : Fin k) :
    ⟪colorL2 (μ := μ) hc i, colorL2 hd i⟫_ℝ = 0 := by
  rw [L2.inner_def, ← integral_zero Ω ℝ (μ := μ)]
  apply integral_congr_ae
  filter_upwards [coeFn_colorL2 (μ := μ) hc i, coeFn_colorL2 (μ := μ) hd i] with x h₁ h₂
  by_cases hx : c x = i
  · simp [h₁,h₂,hx,show d x ≠ i by simpa [← hx] using (hne x).symm]
  · simp [h₁,hx]
end Color
end HN
