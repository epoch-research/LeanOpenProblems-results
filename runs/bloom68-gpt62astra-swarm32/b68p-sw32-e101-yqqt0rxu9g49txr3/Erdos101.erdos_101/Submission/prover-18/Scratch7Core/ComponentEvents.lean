import Submission.Scratch7Core.ConnectedSelection

/-!
# Mass retained by the uniform component

The event measure `ν` need not be the probability measure of samples. An event
in `E` carries an active incident label `tag`. It survives exactly for the one
representative of its class. The expected retained event mass is thus the
integral over `E` of the reciprocal component count, strictly positive if
`ν E > 0`. The last theorem identifies this mass as the expected thinned count
under the extended sample law when a sample-dependent event kernel is given.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace Erdos101.ComponentSelection

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]

namespace RelField

variable (R : RelField Ω)

/-- Local event test, equally usable on sample, Palm, or Campbell spaces. -/
def retained (π : Z → Ω) (tag : Z → ℕ) (E : Set Z) : Set (Z × ℕ) :=
  {p | p.1 ∈ E ∧ R.rel (π p.1) (tag p.1) p.2}

theorem measurableSet_retained {π : Z → Ω} {tag : Z → ℕ} {E : Set Z}
    (hπ : Measurable π) (ht : Measurable tag) (hE : MeasurableSet E) :
    MeasurableSet (R.retained π tag E) :=
  (measurable_fst hE).inter <| (R.measurable_rel_eval (hπ.comp measurable_fst)
    (ht.comp measurable_fst) measurable_snd).setOf

/-- The conditional probability that a given active event-label survives. -/
theorem kernel_related {w : Ω} (hg : R.reps.Good w) {i : ℕ} (hi : i ∈ R.active w) :
    R.reps.kernel w {n | R.rel w i n} = ((R.reps.fiber w).ncard : ℝ≥0∞)⁻¹ := by
  have e : R.reps.fiber w ∩ {n | R.rel w i n} = {R.least w i} := by
    ext n
    exact ⟨fun h => ((R.rel_iff_eq_rep hi h.1).1 h.2).symm, fun h => by
      obtain rfl : n = R.least w i := h
      exact ⟨R.least_mem hi, R.rel_least hi⟩⟩
  rw [R.reps.kernel_eq hg, uniformOn_eq_inv_mul_ncard hg.1, e]
  simp

/-- Palm/event-space identity, valid for any s-finite event measure. `Good` and activity
are required only at a.e. true event, not at unrelated flags. -/
theorem retained_mass {ν : Measure Z} [SFinite ν] {π : Z → Ω} (hπ : Measurable π)
    {tag : Z → ℕ} (ht : Measurable tag) {E : Set Z} (hE : MeasurableSet E)
    (hg : ∀ᵐ z ∂ν, z ∈ E → R.reps.Good (π z) ∧ tag z ∈ R.active (π z)) :
    (R.reps.pullback π hπ).law ν (R.retained π tag E) =
      ∫⁻ z in E, ((R.reps.fiber (π z)).ncard : ℝ≥0∞)⁻¹ ∂ν := by
  rw [Measure.compProd_apply (R.measurableSet_retained hπ ht hE), ← lintegral_indicator hE]
  apply lintegral_congr_ae
  filter_upwards [hg] with z hz
  by_cases h : z ∈ E
  · rw [indicator_of_mem h]
    have e : Prod.mk z ⁻¹' R.retained π tag E = {n | R.rel (π z) (tag z) n} := by
      ext n
      exact ⟨fun a => a.2, fun a => ⟨h, a⟩⟩
    rw [e]
    exact R.kernel_related (hz h).1 (hz h).2
  · rw [indicator_of_notMem h]
    have e : Prod.mk z ⁻¹' R.retained π tag E = ∅ := eq_empty_of_forall_notMem (fun _ a => h a.1)
    rw [e, measure_empty]

theorem retained_mass_pos {ν : Measure Z} [SFinite ν] {π : Z → Ω} (hπ : Measurable π)
    {tag : Z → ℕ} (ht : Measurable tag) {E : Set Z} (hE : MeasurableSet E) (hpos : 0 < ν E)
    (hg : ∀ᵐ z ∂ν, z ∈ E → R.reps.Good (π z) ∧ tag z ∈ R.active (π z)) :
    0 < (R.reps.pullback π hπ).law ν (R.retained π tag E) := by
  apply (R.reps.pullback π hπ).law_pos (R.measurableSet_retained hπ ht hE) hpos
  filter_upwards [hg] with z hz he
  exact ⟨(hz he).1, R.least (π z) (tag z), R.least_mem (hz he).2, he, R.rel_least (hz he).2⟩

end RelField

/-- Tonelli with two sample-dependent kernels, swapping only their two marks and keeping the
same base sample. Neither mark kernel need be independent of the sample. -/
theorem lintegral_swap_marks {L : Type*} [MeasurableSpace L] (μ : Measure Ω) [SFinite μ]
    (κ : Kernel Ω L) (η : Kernel Ω Z) [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (b : (Ω × L) × Z → ℝ≥0∞) (hb : Measurable b) :
    (∫⁻ p, ∫⁻ z, b (p, z) ∂η p.1 ∂(μ ⊗ₘ κ)) =
      ∫⁻ q, ∫⁻ l, b ((q.1, l), q.2) ∂κ q.1 ∂(μ ⊗ₘ η) := by
  have hm : Measurable (fun p : Ω × L => ∫⁻ z, b (p, z) ∂η p.1) :=
    hb.lintegral_kernel_prod_right' (κ := Kernel.prodMkRight L η)
  have hswap : Measurable (fun q : (Ω × Z) × L => b ((q.1.1, q.2), q.1.2)) :=
    hb.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  have hm' : Measurable (fun q : Ω × Z => ∫⁻ l, b ((q.1, l), q.2) ∂κ q.1) :=
    hswap.lintegral_kernel_prod_right' (κ := Kernel.prodMkRight Z κ)
  rw [Measure.lintegral_compProd hm, Measure.lintegral_compProd hm']
  apply lintegral_congr
  intro w
  exact lintegral_lintegral_swap (μ := κ w) (ν := η w) <|
    (hb.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable

namespace RelField

variable (R : RelField Ω)

/-- Expected mass under the extended *sample law* equals mass under the extended *event law*.
`K w` can be an unnormalized counting kernel: the same label is used for all events of `w`. -/
theorem expected_retained_eq_event_mass (μ : Measure Ω) [SFinite μ] (K : Kernel Ω Z) [IsSFiniteKernel K]
    {tag : Ω × Z → ℕ} (ht : Measurable tag) {E : Set (Ω × Z)} (hE : MeasurableSet E) :
    (∫⁻ p, K p.1 {z | (p.1, z) ∈ E ∧ R.rel p.1 (tag (p.1, z)) p.2} ∂(R.reps.law μ)) =
      (R.reps.pullback Prod.fst measurable_fst).law (μ ⊗ₘ K) (R.retained Prod.fst tag E) := by
  let B := R.retained Prod.fst tag E
  have hB : MeasurableSet B := R.measurableSet_retained measurable_fst ht hE
  let U := fun q : (Ω × ℕ) × Z => ((q.1.1, q.2), q.1.2)
  have hU : Measurable U := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  let b : (Ω × ℕ) × Z → ℝ≥0∞ := (U ⁻¹' B).indicator 1
  have hb : Measurable b := measurable_const.indicator (hU hB)
  have h1 (p : Ω × ℕ) : (∫⁻ z, b (p, z) ∂K p.1) = K p.1 (Prod.mk p ⁻¹' U ⁻¹' B) :=
    lintegral_indicator_one (measurable_prodMk_left (hU hB))
  have h2 (q : Ω × Z) : (∫⁻ n, b ((q.1, n), q.2) ∂R.reps.kernel q.1) =
      R.reps.kernel q.1 (Prod.mk q ⁻¹' B) := lintegral_indicator_one (measurable_prodMk_left (x := q) hB)
  have hswap := lintegral_swap_marks μ R.reps.kernel K b hb
  simp only [h1, h2] at hswap
  rw [Measure.compProd_apply hB]
  exact hswap

/-- The analogous identity on the representative graph (no artificial off-support samples). -/
theorem expected_retained_onSelected (μ : Measure Ω) [SFinite μ] (K : Kernel Ω Z) [IsSFiniteKernel K]
    {tag : Ω × Z → ℕ} (ht : Measurable tag) {E : Set (Ω × Z)} (hE : MeasurableSet E)
    (hg : ∀ᵐ w ∂μ, R.reps.Good w) :
    (∫⁻ p : R.Selected, K p.val.1 {z | (p.val.1, z) ∈ E ∧ R.rel p.val.1 (tag (p.val.1, z)) p.val.2}
      ∂(R.reps.carrierLaw μ)) =
      (R.reps.pullback Prod.fst measurable_fst).law (μ ⊗ₘ K) (R.retained Prod.fst tag E) := by
  let B := R.retained Prod.fst tag E
  have hB : MeasurableSet B := R.measurableSet_retained measurable_fst ht hE
  let U := fun q : (Ω × ℕ) × Z => ((q.1.1, q.2), q.1.2)
  have hU : Measurable U := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  let count := fun p : Ω × ℕ => K p.1 (Prod.mk p ⁻¹' U ⁻¹' B)
  have hm : Measurable count := Kernel.measurable_kernel_prodMk_left (κ := Kernel.prodMkRight ℕ K) (hU hB)
  change (∫⁻ p : R.Selected, count p.val ∂(R.reps.carrierLaw μ)) = _
  rw [(R.reps.measurePreserving_val hg).lintegral_comp hm]
  exact R.expected_retained_eq_event_mass μ K ht hE

/-- Positive expected thinned true-event mass on the *actual representative graph*. -/
theorem expected_retained_pos {μ : Measure Ω} [SFinite μ] (K : Kernel Ω Z) [IsSFiniteKernel K]
    {tag : Ω × Z → ℕ} (ht : Measurable tag) {E : Set (Ω × Z)} (hE : MeasurableSet E)
    (hpos : 0 < (μ ⊗ₘ K) E) (hg : ∀ᵐ w ∂μ, R.reps.Good w)
    (ha : ∀ᵐ q ∂(μ ⊗ₘ K), q ∈ E → tag q ∈ R.active q.1) :
    0 < ∫⁻ p : R.Selected, K p.val.1 {z | (p.val.1, z) ∈ E ∧ R.rel p.val.1 (tag (p.val.1, z)) p.val.2}
      ∂(R.reps.carrierLaw μ) := by
  rw [R.expected_retained_onSelected μ K ht hE hg]
  apply R.retained_mass_pos measurable_fst ht hE hpos
  have hg' : ∀ᵐ q ∂(μ ⊗ₘ K), R.reps.Good q.1 :=
    Measure.ae_compProd_of_ae_ae (measurable_fst R.reps.measurableSet_good)
      (hg.mono fun w hw => ae_of_all _ fun _ => hw)
  filter_upwards [ha, hg'] with q hq hw he
  exact ⟨hw, hq he⟩

end RelField
end Erdos101.ComponentSelection
