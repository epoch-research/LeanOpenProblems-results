import Submission.HNWork.GaussianDual

/-! # Conditional singleton masses under stationary refinement

No countability of the fibers of the refinement is needed. The mass of a point
under the coarse conditional is the product of the fine singleton mass and the
coarse conditional probability of the fine observation. -/

noncomputable section
open Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace HNWork.Fiber

variable {X S R : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace S] [MeasurableEq S] [MeasurableSpace R] [MeasurableEq R]
  (μ : Measure X) [IsFiniteMeasure μ]

abbrev Law (p : X → S) := condDistrib id p μ

omit [MeasurableEq S] in
theorem law_comp (p : X → S) (hp : Measurable p) : Law μ p ∘ₘ μ.map p = μ := by
  simpa only [Measure.map_id] using condDistrib_comp_map (μ := μ) hp.aemeasurable aemeasurable_id

/-- The regular conditional law is carried by the observed fiber. -/
theorem law_fiber (p : X → S) (hp : Measurable p) :
    ∀ᵐ a ∂μ.map p, ∀ᵐ x ∂Law μ p a, p x = a := by
  apply Measure.ae_ae_of_ae_compProd (p := fun z : S × X ↦ p z.2 = z.1)
  rw [compProd_map_condDistrib aemeasurable_id]
  exact (ae_map_iff (hp.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (hp.comp measurable_snd) measurable_fst)).2 (ae_of_all _ fun _ ↦ rfl)

/-- Reconstruction and fiber support characterize a disintegration. -/
theorem law_unique (p : X → S) (hp : Measurable p) (K : Kernel S X) [IsFiniteKernel K]
    (hcomp : K ∘ₘ μ.map p = μ) (hsupp : ∀ᵐ a ∂μ.map p, ∀ᵐ x ∂K a, p x = a) :
    Law μ p =ᵐ[μ.map p] K := by
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hp measurable_id
  let J := μ.map p ⊗ₘ K
  have hJ : J.map Prod.snd = μ := (Measure.snd_compProd _ _).trans hcomp
  have hh : ∀ᵐ z : S × X ∂J, p z.2 = z.1 := Measure.ae_compProd_of_ae_ae
    (measurableSet_eq_fun (hp.comp measurable_snd) measurable_fst) hsupp
  calc μ.map (fun x ↦ (p x, id x)) = (J.map Prod.snd).map (fun x ↦ (p x, id x)) := by rw [hJ]
       _ = J.map ((fun x ↦ (p x, id x)) ∘ Prod.snd) := Measure.map_map (hp.prodMk measurable_id) measurable_snd
       _ = J.map id := Measure.map_congr (hh.mono fun z hz ↦ Prod.ext hz rfl)
       _ = J := Measure.map_id

/-- Probability of the sampled singleton in its conditional law. -/
def mass (p : X → S) (x : X) : ℝ≥0∞ := Law μ p (p x) {x}

omit [MeasurableEq S] in
theorem measurable_mass (p : X → S) (hp : Measurable p) : Measurable (mass μ p) := by
  have hs (x : X) : Prod.mk x ⁻¹' diagonal X = {x} := Set.ext fun _ ↦ eq_comm
  unfold mass
  simpa only [hs, Kernel.comap_apply] using
    Kernel.measurable_kernel_prodMk_left (κ := (Law μ p).comap p hp) (measurableSet_diagonal (α := X))

omit [MeasurableEq S] in
theorem mass_le_one (p : X → S) (x : X) : mass μ p x ≤ 1 := prob_le_one

/-- With nested observations, the chain rule holds even when some observed
fibers have zero mass. It is not a division formula on those fibers. -/
theorem mass_chain (p : X → S) (q : X → R) (hp : Measurable p) (hq : Measurable q)
    (href : ∀ x z, q x = q z → p x = p z) :
    ∀ᵐ x ∂μ, mass μ p x = mass μ q x * Law μ p (p x) (q ⁻¹' {q x}) := by
  let K := Law μ p
  let L := Law μ q
  let D := (L.comap q hq) ∘ₖ K
  have hcomp : D ∘ₘ μ.map p = μ := by
    dsimp only [D]; rw [← Measure.comp_assoc, law_comp μ p hp,
      ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc, Measure.deterministic_comp_eq_map,
      law_comp μ q hq]
  have hgood : ∀ᵐ a ∂μ.map p, ∀ᵐ u ∂K a, ∀ᵐ z ∂L (q u), q z = q u := by
    apply Measure.ae_ae_of_ae_comp (κ := K)
    rw [law_comp μ p hp]
    exact ae_of_ae_map hq.aemeasurable (law_fiber μ q hq)
  have hsupp : ∀ᵐ a ∂μ.map p, ∀ᵐ z ∂D a, p z = a := by
    filter_upwards [law_fiber μ p hp, hgood] with a ha hg
    apply Kernel.ae_comp_of_ae_ae (measurableSet_eq_fun hp measurable_const)
    filter_upwards [ha, hg] with u hu hz
    exact hz.mono fun z h ↦ (href z u h).trans hu
  have heq := law_unique μ p hp D hcomp hsupp
  filter_upwards [ae_of_ae_map hp.aemeasurable heq, ae_of_ae_map hp.aemeasurable hgood] with x hx hg
  change K (p x) {x} = _
  nth_rw 1 [hx]
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton x)]
  let t := q ⁻¹' ({q x} : Set R)
  have ht : MeasurableSet t := hq (measurableSet_singleton _)
  calc (∫⁻ u, (L.comap q hq) u {x} ∂K (p x)) = ∫⁻ u, t.indicator (fun _ ↦ mass μ q x) u ∂K (p x) := by
         apply lintegral_congr_ae
         filter_upwards [hg] with u hu
         by_cases h : u ∈ t
         · rw [indicator_of_mem h]; change L (q u) {x} = L (q x) {x}; rw [show q u = q x from h]
         · rw [indicator_of_notMem h]; change L (q u) {x} = 0
           apply measure_mono_null (t := {z | ¬q z = q u}) _ (ae_iff.mp hu)
           rintro _ rfl he; exact h he.symm
       _ = _ := by rw [lintegral_indicator ht, setLIntegral_const]

/-- In a stationary injective dynamics, the fine singleton probability has the
same law as the coarse one. The chain rule makes the inequality pointwise,
so equality holds almost everywhere. Positive atoms see only one fine fiber. -/
theorem stationary_refine (p : X → S) (hp : Measurable p) (F : X → X)
    (hF : MeasurePreserving F μ μ) (hi : Injective F)
    (href : ∀ x z, p (F x) = p (F z) → p x = p z) :
    ∀ᵐ x ∂μ, mass μ p x = mass μ p (F x) ∧
      (mass μ p x ≠ 0 → ∀ᵐ z ∂Law μ p (p x), p (F z) = p (F x)) := by
  let q := p ∘ F
  have hq : Measurable q := hp.comp hF.measurable
  have hm : Law μ p =ᵐ[μ.map q] condDistrib F q μ := by
    have h := condDistrib_map (X := p) (Y := id) (ν := μ) hp.aemeasurable aemeasurable_id hF.measurable.aemeasurable
    change condDistrib id p μ =ᵐ[μ.map (p ∘ F)] condDistrib F (p ∘ F) μ
    simpa only [hF.map_eq, id_comp] using h
  have hL := hm.trans (condDistrib_comp (μ := μ) q aemeasurable_id hF.measurable)
  have hh : ∀ᵐ x ∂μ, mass μ q x = mass μ p (F x) := by
    filter_upwards [ae_of_ae_map hq.aemeasurable hL] with x hx
    change Law μ q (q x) {x} = Law μ p (q x) {F x}
    rw [hx, Kernel.map_apply' _ hF.measurable _ (measurableSet_singleton _), show F ⁻¹' {F x} = {x} from Set.ext fun _ ↦ hi.eq_iff]
  have hc := mass_chain μ p q hp hq href
  have hle : ∀ᵐ x ∂μ, mass μ p x ≤ mass μ p (F x) := by
    filter_upwards [hc, hh] with x hx he
    rw [hx, he]; exact mul_le_of_le_one_right' prob_le_one
  have me := measurable_mass μ p hp
  have he := ae_eq_of_ae_le_of_lintegral_le hle (ne_top_of_le_ne_top (by simp : ∫⁻ _, (1 : ℝ≥0∞) ∂μ ≠ ∞)
    (lintegral_mono (mass_le_one μ p))) (me.comp hF.measurable).aemeasurable
    (le_of_eq (by rw [← lintegral_map me hF.measurable, hF.map_eq]))
  filter_upwards [he, hc, hh] with x hx hc' hh'
  refine ⟨hx, fun hpos ↦ ?_⟩
  rw [hh', ← hx] at hc'
  exact (mem_ae_iff_prob_eq_one (hq (measurableSet_singleton _))).2 <|
    (ENNReal.mul_eq_left hpos (measure_ne_top _ _)).mp hc'.symm

end HNWork.Fiber
