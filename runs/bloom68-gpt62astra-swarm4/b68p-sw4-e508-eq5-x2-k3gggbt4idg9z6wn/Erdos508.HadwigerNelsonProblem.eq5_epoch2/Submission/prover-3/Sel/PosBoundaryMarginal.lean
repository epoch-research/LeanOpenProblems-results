import Submission.Sel.PosBoundaryTransfer

/-! Geometric absolute continuity of angle-difference marginals. Instead of Sard's
theorem or stratification of analytic zero sets, invert two circle constraints.
Away from coincident circles there are at most two explicit differentiable sheets;
tangent circles have a separate, differentiable midpoint sheet. -/
namespace HNSel.PosBoundary
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]
lemma phase_ne (x : ℝ) : phase x ≠ 0 := Complex.exp_ne_zero _
lemma continuous_phase : Continuous phase := by unfold phase; fun_prop

noncomputable def heightSq (q : ℂ) := 1 / Complex.normSq q - 1/4
noncomputable def sheet (e : Bool) (q : ℂ) :=
  q * ((1/2 : ℂ) + (if e then 1 else -1) * (Real.sqrt (heightSq q) : ℂ) * Complex.I)

lemma one_sheet {q u : ℂ} (hq : q ≠ 0) (hu : ‖u‖ = 1) (hv : ‖q-u‖ = 1) :
    ∃ e, u = sheet e q := by
  let a := u / q
  have hau : Complex.normSq a = 1 / Complex.normSq q := by
    rw [show a = u / q by rfl, map_div₀, ← Complex.sq_norm u, hu, one_pow]
  have hav : Complex.normSq (1-a) = 1 / Complex.normSq q := by
    rw [show 1-a = (q-u)/q by rw [sub_div,div_self hq], map_div₀,
      ← Complex.sq_norm (q-u), hv, one_pow]
  rw [Complex.normSq_apply] at hau hav
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub] at hav
  have hre : a.re = 1/2 := by nlinarith
  have him : a.im ^ 2 = heightSq q := by unfold heightSq; rw [hre] at hau; nlinarith
  have habs : Real.sqrt (heightSq q) = |a.im| := by rw [← him, Real.sqrt_sq_eq_abs]
  have hsolve (e : Bool) (H : a.im = (if e then 1 else -1 : ℝ) * Real.sqrt (heightSq q)) :
      u = sheet e q := by
    have h : a = (1/2 : ℂ) + (if e then 1 else -1) * (Real.sqrt (heightSq q) : ℂ) * Complex.I := by
      cases e <;> apply Complex.ext <;> norm_num at H ⊢ <;> first | exact hre | exact H
    rw [sheet, ← h, mul_comm, div_mul_cancel₀ u hq]
  by_cases ha : 0 ≤ a.im
  · exact ⟨true,hsolve _ (by simp [habs, abs_of_nonneg ha])⟩
  · exact ⟨false,hsolve _ (by simp [habs, abs_of_neg (lt_of_not_ge ha)])⟩

lemma sheet_diff (e : Bool) {q : ℂ} (h₁ : q ≠ 0) (h₂ : heightSq q ≠ 0) :
    DifferentiableAt ℝ (sheet e) q := by
  have h : Complex.normSq q ≠ 0 := by simpa using h₁
  have hd : DifferentiableAt ℝ heightSq q := by
    unfold heightSq
    have hn : DifferentiableAt ℝ (fun z : ℂ => Complex.normSq z) q := by
      simp only [Complex.normSq_apply]; fun_prop
    fun_prop (disch := assumption)
  unfold sheet
  fun_prop (disch := first | exact hd.sqrt h₂ | assumption)

lemma null_im_preimage {Z : Set ℝ} (hZ : volume Z = 0) : volume (Complex.im ⁻¹' Z) = 0 :=
  (Measure.quasiMeasurePreserving_snd.comp Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving).preimage_null hZ

/-- If two marked phases are inverse endpoints of two posed sites, their difference
has a.c. distribution in the translating plane. At a repeated site we require two
different endpoints, but no differentiability or angle conventions on the marks. -/
theorem difference_ac_on (D : Set ℂ) (p₁ p₂ : ℂ) (f g : ℂ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hu : ∀ b ∈ D, ‖b + p₁ - phase (f b)‖ = 1)
    (hv : ∀ b ∈ D, ‖b + p₂ - phase (g b)‖ = 1)
    (hd : ∀ b ∈ D, p₁ ≠ p₂ ∨ phase (f b) ≠ phase (g b)) :
    (volume.restrict D).map (fun b => g b - f b) ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro Z hZm hZ
  have hm : Measurable (fun b => g b - f b) := hg.sub hf
  rw [Measure.map_apply hm hZm, Measure.restrict_apply (hZm.preimage hm)]
  let Q (s : ℂ) := p₁ - p₂ + (phase s.im - 1) * phase s.re
  let P (s : ℂ) := phase s.re - p₁
  let S := Complex.im ⁻¹' Z
  have hS : volume S = 0 := null_im_preimage hZ
  have hq : Differentiable ℝ Q := by unfold Q phase; fun_prop
  have hp : Differentiable ℝ P := by unfold P phase; fun_prop
  let K := {s | s ∈ S ∧ Q s ≠ 0 ∧ heightSq (Q s) ≠ 0}
  let V (e : Bool) := (fun s => P s + sheet e (Q s)) '' K
  let T := (fun s => P s + Q s/2) '' S
  let W (e : Bool) := sphere (sheet e (p₁-p₂) - p₁) 1
  have hV (e : Bool) : volume (V e) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
      (measure_mono_null (fun _ h => h.1 : K ⊆ S) hS)
    intro s hs
    exact ((hp s).add ((sheet_diff e hs.2.1 hs.2.2).comp s (hq s))).differentiableWithinAt
  have hT : volume T = 0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume ((show Differentiable ℝ (fun s => P s + Q s/2) by unfold P Q phase; fun_prop).differentiableOn) hS
  have hW (e : Bool) : volume (W e) = 0  := Measure.addHaar_sphere volume _ _
  refine measure_mono_null (t := (⋃ e, V e) ∪ T ∪ ⋃ e, W e) ?_
    (measure_union_null (measure_union_null (measure_iUnion_null hV) hT) (measure_iUnion_null hW))
  intro b hb
  let s : ℂ := ⟨f b, g b - f b⟩
  have hs : s ∈ S := hb.1
  have hphase : phase s.im * phase s.re = phase (g b) := by
    rw [← phase_add]; simp [s]
  have H : Q s = (b + p₁ - phase (f b)) - (b + p₂ - phase (g b)) := by
    dsimp only [Q]
    rw [sub_mul, hphase, one_mul]; dsimp [s]; ring
  have u := hu b hb.2
  have v := hv b hb.2
  by_cases h : Q s = 0
  · rw [H,sub_eq_zero] at h
    have he : p₁-p₂ = phase (f b)-phase (g b) := by linear_combination h
    have hd' : p₁-p₂ ≠ 0 := by
      intro hz
      exact (hd b hb.2).elim (fun h => h (sub_eq_zero.mp hz)) (fun h => h (sub_eq_zero.mp (he ▸ hz)))
    obtain ⟨e,he'⟩ := one_sheet (u := phase (f b)) hd' (norm_phase _)
      (by rw [he, sub_right_comm, sub_self, zero_sub, norm_neg, norm_phase])
    right; refine mem_iUnion.mpr ⟨e,?_⟩
    rw [mem_sphere,dist_eq_norm, ← he']
    exact (show b - (phase (f b) - p₁) = b + p₁ - phase (f b) by ring) ▸ u
  · obtain ⟨e,he⟩ := one_sheet (u := b+p₁-phase (f b)) h u
      (by rw [H,sub_right_comm,sub_self,zero_sub,norm_neg,v])
    have he' : P s + sheet e (Q s) = b := by rw [← he]; dsimp [P,s]; ring
    left
    by_cases h' : heightSq (Q s) = 0
    · right; refine ⟨s,hs,?_⟩
      simpa [sheet,h',div_eq_mul_inv] using he'
    · left; exact mem_iUnion.mpr ⟨e,s,⟨hs,h,h'⟩,he'⟩

end HNSel.PosBoundary
