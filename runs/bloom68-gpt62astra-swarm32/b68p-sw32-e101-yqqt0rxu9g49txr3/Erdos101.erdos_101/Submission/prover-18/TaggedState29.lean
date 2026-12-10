import Mathlib

/-! Closed-cell Campbell law for an occurrence ID with a base-dependent type readout.
The success set may depend on the joint passive/coefficients, not on unrelated latent data. -/
namespace Erdos101.TaggedState29
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal ProbabilityTheory
variable {Ω B I U D : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace I]
  [MeasurableSpace U] [MeasurableSpace D]

/-- The probability/finite measure on the base stays as a probability factor when restricting
only the other, jointly observed factor. No normalization or positive-mass premise. -/
theorem restrict_state {μ : Measure Ω} {P : Measure B} {Q : Measure D} [SFinite P] [SFinite Q]
    {π : Ω → B} {d : Ω → D} (hπ : Measurable π) (hd : Measurable d)
    (hj : μ.map (fun x => (π x,d x)) = P.prod Q) {s : Set D} (hs : MeasurableSet s) :
    (μ.restrict (d ⁻¹' s)).map (fun x => (π x,d x)) = P.prod (Q.restrict s) := by
  have he : (d ⁻¹' s) = (fun x => (π x,d x)) ⁻¹' (univ ×ˢ s) := by ext; simp
  rw [he, ← Measure.restrict_map (hπ.prodMk hd) (MeasurableSet.univ.prod hs), hj, ← Measure.prod_restrict,Measure.restrict_univ]

/-- Count the selected IDs with `J` over one base sample and keep the mark from that SAME
sample. Both the ID counts and the observed type of an ID can be arbitrary Borel functions
of the base. No independence is assumed at the ID or quartet level. -/
theorem marked_source_eq {μ : Measure Ω} {P : Measure B} {Q : Measure D}
    [SFinite μ] [SFinite P] [SFinite Q] (J : Kernel B I) [IsSFiniteKernel J] {π : Ω → B}
    {d : Ω → D} (hπ : Measurable π) (hd : Measurable d) (hj : μ.map (fun x => (π x,d x)) = P.prod Q)
    {t : B × I → U} (ht : Measurable t) :
    (μ ⊗ₘ J.comap π hπ).map (fun z => (t (π z.1,z.2),d z.1)) = ((P ⊗ₘ J).map t).prod Q := by
  let K := (Kernel.id ×ₖ J).map t
  have hK (b) (S : Set U) (hs : MeasurableSet S) : K b S = J b ((fun i => t (b,i)) ⁻¹' S) :=
    (Kernel.map_apply' _ ht _ hs).trans (Kernel.id_prod_apply' J b (ht hs))
  have hk : K ∘ₘ P = (P ⊗ₘ J).map t := by
    rw [Measure.compProd_eq_comp_prod, ← Measure.map_comp _ _ ht]
  have hm : Measurable (fun z : Ω × I => (t (π z.1,z.2),d z.1)) :=
    (ht.comp ((hπ.comp measurable_fst).prodMk measurable_snd)).prodMk (hd.comp measurable_fst)
  ext S hs
  rw [Measure.map_apply hm hs,Measure.compProd_apply (hm hs),← hk,Measure.prod_comp_left,← hj,
    Measure.bind_apply hs (Kernel.aemeasurable _),lintegral_map (Kernel.measurable_coe _ hs) (hπ.prodMk hd)]
  apply lintegral_congr
  intro x
  rw [Kernel.parallelComp_apply,Kernel.id_apply,Measure.prod_dirac,Measure.map_apply measurable_prodMk_right hs,hK _ _ (measurable_prodMk_right hs)]
  rfl

/-- Actual success-submeasure form. Occurrence IDs/reads upstairs need coincide with the true
base IDs/reads only a.e.; active-mask agreement is sufficient. The total pair intensity may be
zero. Taking `d=(situation,coefficient)` lets one restrict to the success flag while retaining
that entire joint state. -/
theorem success_source_eq {μ : Measure Ω} {P : Measure B} [IsFiniteMeasure μ] [IsProbabilityMeasure P]
    (J : Kernel B I) [IsSFiniteKernel J] (A : Kernel Ω I) [IsSFiniteKernel A]
    {π : Ω → B} {d : Ω → D} (hπ : Measurable π) (hd : Measurable d)
    (hj : μ.map (fun x => (π x,d x)) = P.prod (μ.map d)) {s : Set D} (hs : MeasurableSet s)
    {t : B × I → U} (ht : Measurable t) (read : Ω × I → U)
    (hA : ∀ᵐ x ∂μ, A x = J (π x))
    (hr : read =ᵐ[μ ⊗ₘ A] fun z => t (π z.1,z.2)) :
    let μs := μ.restrict (d ⁻¹' s)
    (μs ⊗ₘ A).map (fun z => (read z,d z.1)) = ((P ⊗ₘ J).map t).prod (μs.map d) := by
  dsimp only
  have hR := restrict_state hπ hd hj hs
  rw [Measure.restrict_map hd hs] at hR
  have hAR : A =ᵐ[μ.restrict (d ⁻¹' s)] J.comap π hπ := ae_restrict_of_ae hA
  have hle : (μ.restrict (d ⁻¹' s) ⊗ₘ A) ≤ (μ ⊗ₘ A) := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [Measure.compProd_apply hS,Measure.compProd_apply hS]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hrr : read =ᵐ[μ.restrict (d ⁻¹' s) ⊗ₘ A] fun z => t (π z.1,z.2) := (Measure.absolutelyContinuous_of_le hle).ae_le hr
  rw [Measure.map_congr (hrr.mono fun z hz => congrArg (fun a => (a,d z.1)) hz), Measure.compProd_congr hAR]
  exact marked_source_eq J hπ hd hR ht

omit [MeasurableSpace I] in
/-- Each physical line-pair ID contributes one copy of its type, with all IDs kept
separate until the very last pushforward. This is the type-law presentation used by
`PairAperture.actual`. -/
theorem sum_named {μ : Measure Ω} {P : Measure B} {Q : Measure D} [SFinite P] [SFinite Q]
    {π : Ω → B} {d : Ω → D} (hπ : Measurable π) (hd : Measurable d) (hj : μ.map (fun x => (π x,d x)) = P.prod Q)
    {E : I → Set B} (hE : ∀ i, MeasurableSet (E i)) {t : I → B → U} (ht : ∀ i, Measurable (t i)) :
    Measure.sum (fun i => (μ.restrict (π ⁻¹' E i)).map (fun x => (t i (π x),d x))) =
      (Measure.sum (fun i => (P.restrict (E i)).map (t i))).prod Q := by
  rw [Measure.prod_sum_left]
  apply congrArg Measure.sum
  funext i
  have he : (π ⁻¹' E i) = (fun x => (π x,d x)) ⁻¹' (E i ×ˢ (univ : Set D)) := by ext; simp
  have hR : (μ.restrict (π ⁻¹' E i)).map (fun x => (π x,d x)) = (P.restrict (E i)).prod Q := by
    rw [he, ← Measure.restrict_map (hπ.prodMk hd) ((hE i).prod .univ), hj, ← Measure.restrict_prod_eq_prod_univ]
  calc
    _ = ((μ.restrict (π ⁻¹' E i)).map (fun x => (π x,d x))).map (Prod.map (t i) id) := (Measure.map_map ((ht i).prodMap measurable_id) (hπ.prodMk hd)).symm
    _ = _ := by rw [hR, ← Measure.map_prod_map _ _ (ht i) measurable_id, Measure.map_id]

end Erdos101.TaggedState29
