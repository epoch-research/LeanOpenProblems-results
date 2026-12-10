import Submission.Scratch.KSpectrumWeak6

/-! # Closed empirical windows at positive real scales

The integer rectangle rate from `StripErgodic6` suffices. Interpolate *cumulative*
counts by floors and ceilings; an interval with both endpoints moving is not monotone.
For any fixed sequence of real radii tending to infinity, countably many deterministic
upper endpoints are atom-free on a common sample event. Thus the finite sums really
use the closed windows and preserve multiplicities even for coincident records.
-/
noncomputable section
open MeasureTheory Filter Function Set
open scoped Topology NNReal
namespace Erdos101.KRoster.Rows
open StripErgodic SlabWeak

private theorem real_rate_of_nat {f : ℝ → ℝ} {c : ℝ} (hm : Monotone f)
    (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 c)) :
    Tendsto (fun r : ℝ => f r / r) atTop (𝓝 c) := by
  have lift (k : ℝ → ℕ) (hk : Tendsto k atTop atTop)
      (hk' : Tendsto (fun r => (k r : ℝ) / r) atTop (𝓝 1)) :
      Tendsto (fun r : ℝ => f (k r) / r) atTop (𝓝 c) := by
    have h' := (h.comp hk).mul hk'
    rw [mul_one] at h'
    refine h'.congr' ?_
    filter_upwards [hk.eventually_gt_atTop 0] with r hr
    dsimp; field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lift Nat.floor tendsto_nat_floor_atTop tendsto_nat_floor_div_atTop)
    (lift Nat.ceil tendsto_nat_ceil_atTop tendsto_nat_ceil_div_atTop)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact div_le_div_of_nonneg_right (hm (Nat.floor_le hr)) hr
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact div_le_div_of_nonneg_right (hm (Nat.le_ceil r)) hr

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] (R : Rows Ω A)

section Rates
variable [AddAction Plane Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [ErgodicVAdd Plane Ω P] [MeasurableConstVAdd Plane Ω] {m : A → ℝ}

/-- Real radii, not just real endpoints at *integer* radii. The event here works for
all pairs of endpoints and the whole real filter for this tag test. -/
theorem ae_rect_real_radius (H : Law P R.REAL_KERNEL m) {U : Set A} (hU : MeasurableSet U) :
    ∀ᵐ x ∂P, ∀ a b : ℝ, a ≤ b → Tendsto
      (fun r : ℝ => (R.REAL_KERNEL x).real (U ×ˢ Ico (a*r) (b*r)) / r) atTop
      (𝓝 ((R.spectrum P).real U * (b-a))) := by
  filter_upwards [H.ae_rect_rate hU] with x hx
  let K := R.REAL_KERNEL
  let c := (R.spectrum P).real U
  let F := fun v : ℝ => if 0 ≤ v then count K U x 0 v else -count K U x v 0
  have cum (v : ℝ) : Tendsto (fun r : ℝ => F (v*r) / r) atTop (𝓝 (c*v)) := by
    by_cases hv : 0 ≤ v
    · have ht : Tendsto (fun n : ℕ => count K U x 0 (v*n) / n) atTop (𝓝 (c*v)) := by
        simpa only [zero_mul, sub_zero, count, strip] using hx 0 v hv
      refine (real_rate_of_nat (f := fun t => count K U x 0 (v*t))
        (fun _ _ h => H.count_mono U x le_rfl (mul_le_mul_of_nonneg_left h hv)) ht).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      simp [F, mul_nonneg hv hr]
    · have hv' := lt_of_not_ge hv
      have ht : Tendsto (fun n : ℕ => count K U x (v*n) 0 / n) atTop (𝓝 (c * -v)) := by
        simpa only [zero_mul, zero_sub, count, strip] using hx v 0 hv'.le
      have h := (real_rate_of_nat (f := fun t => count K U x (v*t) 0)
        (fun _ _ h => H.count_mono U x (mul_le_mul_of_nonpos_left h hv'.le) le_rfl) ht).neg
      rw [mul_neg, neg_neg] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      simp [F, not_le.mpr (mul_neg_of_neg_of_pos hv' hr), neg_div]
  have diff {u v : ℝ} (huv : u ≤ v) : count K U x u v = F v - F u := by
    dsimp only [F]; split_ifs with hv hu hu
    · linarith [H.count_split hU x hu huv]
    · linarith [H.count_split hU x (le_of_not_ge hu) hv]
    · exact (hv (hu.trans huv)).elim
    · linarith [H.count_split hU x huv (le_of_not_ge hv)]
  intro a b hab
  have h := (cum b).sub (cum a)
  rw [← mul_sub] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  change _ = count K U x (a*r) (b*r) / r
  rw [diff (mul_le_mul_of_nonneg_right hab hr), sub_div]
end Rates

/-- Exact clamped sum on a caller's finite set of original names, at real radius `r`.
It is intentionally not a probability measure. -/
def realEmpirical (w : Finset ℕ) (r : ℝ) (x : Ω) : FiniteMeasure (A × Icc (-1 : ℝ) 1) :=
  ⟨r.toNNReal⁻¹ • ∑ i ∈ w, Measure.dirac (windowClamp (R.tag x i, R.b x i / r)), inferInstance⟩

private def scale (η : Measure (A × ℝ)) (r : ℝ) : Measure (A × ℝ) :=
  r.toNNReal⁻¹ • η.map (fun p => (p.1, p.2 / r))

private theorem scale_rect (η : Measure (A × ℝ)) {r : ℝ} (hr : 0 < r) {U : Set A}
    (hU : MeasurableSet U) (a b : ℝ) :
    (scale η r).real (U ×ˢ Ico a b) = η.real (U ×ˢ Ico (a*r) (b*r)) / r := by
  have hpre : (fun p : A × ℝ => (p.1, p.2 / r)) ⁻¹' (U ×ˢ Ico a b) = U ×ˢ Ico (a*r) (b*r) := by
    ext p; simp [le_div_iff₀ hr, div_lt_iff₀ hr]
  have hf : Measurable (fun p : A × ℝ => (p.1, p.2 / r)) := by fun_prop
  rw [scale, measureReal_nnreal_smul_apply, NNReal.coe_inv, Real.coe_toNNReal _ hr.le, measureReal_def,
    Measure.map_apply hf (hU.prod measurableSet_Ico), hpre, measureReal_def, div_eq_inv_mul]

variable [MetricSpace A] [CompactSpace A] [BorelSpace A]

omit [CompactSpace A] in
private theorem finite_scale (η : Measure (A × ℝ)) [IsFiniteMeasureOnCompacts η]
    {r : ℝ} (hr : 0 < r) : IsFiniteMeasureOnCompacts (scale η r) := by
  let e := (Homeomorph.refl A).prodCongr (Homeomorph.mulRight₀ r⁻¹ (inv_ne_zero hr.ne'))
  let : IsFiniteMeasureOnCompacts (η.map e) := Measure.IsFiniteMeasureOnCompacts.map η e
  have he : (e : A × ℝ → A × ℝ) = (fun p => (p.1, p.2 / r)) := by
    funext ⟨_,_⟩; simp [e, div_eq_mul_inv]
  simpa only [scale, ← he] using (inferInstance : IsFiniteMeasureOnCompacts (r.toNNReal⁻¹ • η.map e))

omit [BorelSpace A] in
private theorem clamped_clip_eq (x : Ω) {r : ℝ} (hr : 0 < r) (w : Finset ℕ)
    (hw : ∀ i, i ∈ w ↔ R.active x i ∧ |R.b x i| ≤ r) (hb : ∀ i, R.active x i → R.b x i ≠ r)
    [IsFiniteMeasureOnCompacts (scale (R.REAL_KERNEL x) r)] :
    (clip (scale (R.REAL_KERNEL x) r) (-1) 1).map windowClamp = R.realEmpirical w r x := by
  let f := fun p : A × ℝ => (p.1, p.2 / r)
  let S := (univ : Set A) ×ˢ Ico (-1 : ℝ) 1
  have hf : Measurable f := measurable_fst.prodMk (measurable_snd.div_const _)
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ico
  have hw' : ∀ i, i ∈ w ↔ R.active x i ∧ R.read x i ∈ f ⁻¹' S := by
    intro i; rw [hw]; refine and_congr_right fun hi => ?_
    simp [S, f, read, abs_le, le_div_iff₀ hr, div_lt_iff₀ hr, lt_iff_le_and_ne, hb i hi]
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_map, coe_clip]
  change (((r.toNNReal⁻¹ • (R.REAL_KERNEL x).map f).restrict S).map windowClamp) = _
  rw [Measure.restrict_smul, Measure.restrict_map hf hS,
    R.restrict_kernel_eq_finset x (hf hS) w hw', Measure.map_finset_sum hf.aemeasurable,
    Measure.map_smul, Measure.map_finset_sum measurable_windowClamp.aemeasurable]
  simp only [Measure.map_dirac' hf, Measure.map_dirac' measurable_windowClamp]; rfl

variable [AddAction Plane Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [ErgodicVAdd Plane Ω P] [MeasurableConstVAdd Plane Ω] {m : A → ℝ}

/-- Full closed-slot law at any deterministic positive real scales, in particular at `qⁿ`.
Neither the scales nor the window enumeration need be monotone. -/
theorem ae_tendsto_realEmpirical (hl : R.LocFinite) (H : Law P R.REAL_KERNEL m)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop atTop) (W : ℕ → Ω → Finset ℕ)
    (hW : ∀ n x i, i ∈ W n x ↔ R.active x i ∧ |R.b x i| ≤ r n) :
    ∀ᵐ x ∂P, Tendsto (fun n => R.realEmpirical (W n x) (r n) x) atTop
      (𝓝 (R.clampedWindowSpectrum H)) := by
  let : IsFiniteMeasure (R.spectrum P) := H.finite_angular
  let (x : Ω) : IsLocallyFiniteMeasure (R.REAL_KERNEL x) := R.locallyFinite_kernel hl x
  let (n : ℕ) (x : Ω) : IsFiniteMeasureOnCompacts (scale (R.REAL_KERNEL x) (r n)) :=
    finite_scale _ (hr n)
  have hclip := ae_tendsto_clip P (fun n x => scale (R.REAL_KERNEL x) (r n)) (R.spectrum P) (by
    intro U hU a b hab
    filter_upwards [R.ae_rect_real_radius H hU] with x hx
    simp only [scale_rect _ (hr _) hU]
    exact (hx a b (Rat.cast_le.2 hab.le)).comp ht)
  have hs : clip ((R.spectrum P).prod volume) (-1) 1 = R.windowSpectrum H := by
    apply FiniteMeasure.toMeasure_injective
    rw [coe_clip_prod, coe_windowSpectrum, restrict_Ico_eq_restrict_Icc]
  filter_upwards [hclip, ae_all_iff.mpr fun n => R.ae_active_ne_height H (r n)] with x hx hb
  have h := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hx (-1) 1) continuous_windowClamp
  rw [hs] at h
  exact h.congr fun n => R.clamped_clip_eq x (hr n) (W n x) (hW n x) (hb n)

end Erdos101.KRoster.Rows
