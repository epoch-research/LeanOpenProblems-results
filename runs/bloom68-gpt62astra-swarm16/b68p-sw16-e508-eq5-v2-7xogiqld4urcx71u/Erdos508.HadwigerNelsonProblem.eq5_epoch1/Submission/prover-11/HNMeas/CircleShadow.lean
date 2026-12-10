import Submission.HNMeas.CircleSmooth

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric CircleAC CircleSmooth
open scoped Topology ENNReal

namespace CircleShadow

/-- Directed absence of unit collisions between two measurable classes in the averaged sense. -/
def Apart (s t : Set ℂ) : Prop := ∀ᵐ x ∂volume, x ∈ s → ∀ᵐ u ∂σ, x+u ∉ t

lemma n_eq_zero_iff (s : Set ℂ) (x : ℂ) : n s x = 0 ↔ ∀ᵐ u ∂σ, x+u ∉ s := by
  rw [n, measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  · rfl

lemma apart_iff (s t : Set ℂ) : Apart s t ↔ ∀ᵐ x ∂volume, x ∈ s → n t x = 0 := by
  simp only [Apart, n_eq_zero_iff]

lemma apart_minus_iff (s t : Set ℂ) : Apart s t ↔ ∀ᵐ x ∂volume, x ∈ s → ∀ᵐ u ∂σ, x-u ∉ t := by
  have hn := (measurePreserving_neg_circleLaw 1).quasiMeasurePreserving
  constructor <;> intro h <;> filter_upwards [h] with x hx hs <;>
    simpa [sub_eq_add_neg] using hn.ae (hx hs)

lemma measurePreserving_flipStep : MeasurePreserving (fun p : ℂ × ℂ => (p.1+p.2,-p.2))
    (volume.prod σ) (volume.prod σ) :=
  ((MeasurePreserving.id volume).prod (measurePreserving_neg_circleLaw 1)).comp
    (measurePreserving_add_prod volume σ)

lemma apart_joint {s t : Set ℂ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Apart s t ↔ ∀ᵐ p ∂volume.prod σ, p.1 ∈ s → p.1+p.2 ∉ t := by
  rw [ae_prod_iff_ae_ae]
  · unfold Apart
    simp only [eventually_imp_distrib_left]
  · exact (hs.preimage measurable_fst).compl.union ((ht.preimage measurable_add).compl) |>.congr (by tauto_set)

lemma Apart.symm {s t : Set ℂ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : Apart s t) : Apart t s := by
  apply (apart_joint ht hs).2
  have he := measurePreserving_flipStep.quasiMeasurePreserving.ae ((apart_joint hs ht).1 h)
  filter_upwards [he] with p hp ht'
  intro hs'
  have hn : p.1 ∉ t := by simpa using hp hs'
  exact hn ht'

lemma measurable_T {f : ℂ → ℝ} (hf : Measurable f) : Measurable (T f) :=
  ((hf.comp (by fun_prop : Measurable (fun p : ℂ × ℂ => p.1+p.2))).stronglyMeasurable.integral_prod_right').measurable

lemma kernel_null_iff {β : ℂ → ℝ} (hβ : Measurable β) (h0 : ∀x, 0 ≤ β x) (h1 : ∀x, β x ≤ 1)
    (x : ℂ) : T β x = 0 ↔ ∀ᵐ u ∂σ, β (x+u) = 0 := by
  apply integral_eq_zero_iff_of_nonneg (fun _ => h0 _)
  exact Integrable.of_bound (hβ.comp (by fun_prop : Measurable (x+·))).aestronglyMeasurable 1
    (.of_forall fun u => by simpa [Real.norm_eq_abs, abs_of_nonneg (h0 _)] using h1 (x+u))

/-- A local zero shadow of β makes the reverse shadow of the whole test set vanish on β>0. -/
lemma reverse_zero_shadow {β : ℂ → ℝ} (hβ : Measurable β) (h0 : ∀x, 0 ≤ β x) (h1 : ∀x, β x ≤ 1)
    {V : Set ℂ} (hV : MeasurableSet V) (h : ∀ᵐ x ∂volume, x ∈ V → T β x = 0) :
    ∀ᵐ x ∂volume, 0 < β x → n V x = 0 := by
  apply (apart_iff {x | 0 < β x} V).mp
  apply Apart.symm hV (measurableSet_lt measurable_const hβ)
  filter_upwards [h] with x hx hxV
  filter_upwards [(kernel_null_iff hβ h0 h1 _).mp (hx hxV)] with u hu
  simp [hu]

/-- A.e. modifications of Borel classes do not affect averaged two-point tests. -/
lemma ae_sample_add {p : ℂ → Prop} (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂volume, ∀ᵐ u ∂σ, p (x+u) := by
  have he := (quasiMeasurePreserving_add_swap volume σ).ae h
  simpa [add_comm] using ae_ae_of_ae_prod he

lemma kernel_ae_congr {f g : ℂ → ℝ} (h : f =ᵐ[volume] g) : T f =ᵐ[volume] T g := by
  have he := ae_sample_add h
  filter_upwards [he] with x hx
  exact integral_congr_ae hx

lemma Apart.congr {s t s' t' : Set ℂ} (h : Apart s t) (hs : s =ᵐ[volume] s')
    (ht : t =ᵐ[volume] t') : Apart s' t' := by
  have he := ae_sample_add ht
  filter_upwards [hs, he, h] with x hxs hxt hx hxs'
  filter_upwards [hx (hxs.mpr hxs'), hxt] with u hu hw
  exact hw.mpr.mt hu

lemma open_free_of_apart {s : Set ℂ} (hs : IsOpen s) (h : Apart s s) :
    ∀ x ∈ s, ∀ y ∈ s, ‖x-y‖ ≠ 1 := by
  intro x hx y hy hEq
  let d := y - x
  have hd : ‖d‖ = 1 := (norm_sub_rev ..).trans hEq
  let W := s ∩ (·+d) ⁻¹' s
  have hW : IsOpen W := hs.inter (hs.preimage (by fun_prop))
  have hWn : W.Nonempty := ⟨x, hx, by simpa [d] using hy⟩
  have hv := hW.measure_ne_zero volume hWn
  apply hv
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [(apart_iff s s).mp h] with z hz hzm
  have hpos := open_pos_circleLaw (hs.preimage (by fun_prop : Continuous (z+·)))
    (r:=1) ⟨d,hzm.2,by simp [hd]⟩
  exact hpos.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp (hz hzm.1))

end CircleShadow
