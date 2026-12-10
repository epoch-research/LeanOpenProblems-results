import Submission.DensityShellCore
/-! Mixing Lebesgue area with uniform angular rotations: quantitative exclusions around each point. -/
noncomputable section
open Set Filter Metric MeasureTheory Topology
open scoped ENNReal Pointwise
namespace HN.DensityShell
abbrev Ang := AddCircle (1:ℝ)
def dir (u : Ang) : ℂ := ↑u.toCircle
lemma cont_dir : Continuous dir := continuous_subtype_val.comp AddCircle.continuous_toCircle
lemma dir_add (u v : Ang) : dir (u+v) = dir u * dir v := by
  simp [dir,AddCircle.toCircle_add]
@[simp] lemma norm_dir (u : Ang) : ‖dir u‖=1 := Circle.norm_coe _

lemma exists_unit_pair {z : ℂ} (hz : ‖z‖ ≤ 2) : ∃ u : Ang, ‖z-dir u‖ = 1 := by
  by_cases hzero : z=0
  · exact ⟨0, by simp [hzero]⟩
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hzero
  let c : ℂ := z / (‖z‖:ℂ)
  have hc : ‖c‖ = 1 := by simp [c,hr.ne']
  let b : ℝ := Real.sqrt (1-(‖z‖/2)^2)
  have hh : (‖z‖/2)^2 ≤ 1 := by nlinarith [sq_nonneg (‖z‖/2),mul_nonneg (show 0 ≤ 1-‖z‖/2 by linarith) (show 0 ≤ 1+‖z‖/2 by linarith)]
  have hb : b^2=1-(‖z‖/2)^2 := Real.sq_sqrt (by linarith)
  let w : ℂ := ⟨‖z‖/2, b⟩
  have hw : ‖w‖ = 1 := by
    have : ‖w‖^2=1 := by rw [Complex.sq_norm,Complex.normSq_apply]; change ‖z‖/2*(‖z‖/2)+b*b=1; nlinarith
    nlinarith [norm_nonneg w]
  have hw' : ‖(‖z‖:ℂ)-w‖=1 := by
    have : ‖(‖z‖:ℂ)-w‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change (‖z‖-‖z‖/2)*(‖z‖-‖z‖/2)+(0-b)*(0-b)=1
      nlinarith
    nlinarith [norm_nonneg ((‖z‖:ℂ)-w)]
  have hd : ‖c*w‖ = 1 := by rw [norm_mul,hc,hw,mul_one]
  let C : Circle := ⟨c*w,show dist (c*w) 0=1 by rwa [dist_zero_right]⟩
  obtain ⟨u,hu⟩ := (AddCircle.homeomorphCircle (show (1:ℝ)≠0 by norm_num)).surjective C
  rw [AddCircle.homeomorphCircle_apply] at hu
  have hdu : dir u = c*w := congrArg ((↑) : Circle → ℂ) hu
  refine ⟨u, ?_⟩
  rw [hdu]
  have hc' : c*(‖z‖:ℂ)=z := div_mul_cancel₀ _ (by exact_mod_cast hr.ne')
  rw [←hc', ←mul_sub,norm_mul,hc,one_mul,hw']

/-- Rotation about a variable center preserves area and maps the origin disk to its translate. -/
lemma rot_preserving (u : Ang) (p : ℂ) : MeasurePreserving (fun z : ℂ ↦ p+dir u*z) volume volume :=
  (measurePreserving_add_left volume p).comp (rotation u.toCircle).measurePreserving
lemma pre_ball (p : ℂ) (u : Ang) (r : ℝ) : (fun z ↦ p+dir u*z) ⁻¹' ball p r = ball 0 r := by
  ext z; simp [Metric.mem_ball,dist_eq_norm]

lemma rot_disk_measure (u : Ang) (p : ℂ) (r : ℝ) {F : Set ℂ} (hF : MeasurableSet F) :
    (volume.restrict (ball (0:ℂ) r)) ((fun z ↦ p+dir u*z) ⁻¹' F) = volume (F ∩ ball p r) := by
  rw [Measure.restrict_apply (hF.preimage (rot_preserving u p).measurable), ←pre_ball p u r, ←preimage_inter]
  exact (rot_preserving u p).measure_preimage (hF.inter measurableSet_ball).nullMeasurableSet

lemma angular_bound_enn (p : ℂ) {r : ℝ} (hr2 : r≤2) (F : Set ℂ) (hF : MeasurableSet F)
    (E : Set Ang) (_hE : MeasurableSet E)
    (htrans : ∀ (x : ℂ) (u : Ang), x ∈ F → ‖x-(p+dir u)‖ = 1 → u ∈ E) :
    volume (F ∩ ball p r) ≤ volume E * volume (ball (0:ℂ) r) := by
  classical
  let B := ball (0:ℂ) r
  let f : Ang → ℂ → ℝ≥0∞ := fun a z ↦ F.indicator 1 (p+dir a*z)
  have fm : Measurable (Function.uncurry f) := (measurable_const.indicator hF).comp
    (continuous_const.add ((cont_dir.comp continuous_fst).mul continuous_snd)).measurable
  have heq (a : Ang) : ∫⁻ z in B, f a z = volume (F ∩ ball p r) := by
    rw [←rot_disk_measure a p r hF, ←lintegral_indicator_one]
    · rfl
    · exact hF.preimage (rot_preserving a p).measurable
  have hup (z : ℂ) (hz : z∈B) : ∫⁻ a, f a z ≤ volume E := by
    obtain ⟨w,hw⟩ := exists_unit_pair (z:=z) (show ‖z‖≤2 by simpa [B,Metric.mem_ball] using (le_trans (mem_ball.mp hz).le hr2:dist z 0≤2))
    have incl : {a : Ang | p+dir a*z∈F} ⊆ (fun h => h+w) ⁻¹' E := by
      intro a ha
      apply htrans _ (a+w) ha
      rw [dir_add]; simp only [add_sub_add_left_eq_sub,←mul_sub,norm_mul,norm_dir,hw,one_mul]
    calc
      ∫⁻ a, f a z = volume {a : Ang | p+dir a*z ∈ F} :=
        lintegral_indicator_one (hF.preimage (continuous_const.add (cont_dir.mul continuous_const)).measurable)
      _ ≤ volume ((fun h => h+w) ⁻¹' E) := measure_mono incl
      _ = _ := measure_preimage_add_right volume w E
  calc
    volume (F ∩ ball p r) = ∫⁻ a : Ang, ∫⁻ z in B, f a z := by
      simp only [heq,lintegral_const,AddCircle.measure_univ,ENNReal.ofReal_one,mul_one]
    _ = ∫⁻ z in B, ∫⁻ a : Ang, f a z := lintegral_lintegral_swap fm.aemeasurable
    _ ≤ ∫⁻ _ in B, volume E := lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_ball hup)
    _ = volume E * volume (ball (0:ℂ) r) := by simp [B]

lemma disk_bound {s : Set ℂ} (hin : Independent s) (hs : MeasurableSet s) (p : ℂ) {r : ℝ} (hr : 0<r) (hr2 : r≤2) :
    frac s r p ≤ volume.real {u : Ang | absent s (p+dir u)} := by
  let F := {x | full s x}
  let E := {u : Ang | absent s (p+dir u)}
  have hF : MeasurableSet F := measurableSet_full s
  have hE : MeasurableSet E := (measurableSet_absent s).preimage (continuous_const.add cont_dir).measurable
  have heq := angular_bound_enn p hr2 F hF E hE (fun x u hx hu ↦ absent_of_full hs hin hu hx)
  have hae := (ae_restrict_iff' hs).1 (ae_full s)
  have hle : volume (s∩ball p r) ≤ volume (F∩ball p r) := by
    apply measure_mono_ae
    filter_upwards [hae] with x hx
    rintro ⟨hx1,hx2⟩; exact ⟨hx hx1,hx2⟩
  have ht := ENNReal.toReal_mono (show volume E * volume (ball (0:ℂ) r) ≠ ∞ by finiteness) (hle.trans heq)
  change volume.real (s∩ball p r)/volume.real (ball (0:ℂ) r) ≤ _
  apply (div_le_iff₀ (ball_vol_real_pos hr)).2
  simpa only [ENNReal.toReal_mul,measureReal_def] using ht

lemma ae_absent_of_nearFull {s : Set ℂ} (hs : MeasurableSet s) (hin : Independent s)
    {p : ℂ} (hp : nearFull s p) : ∀ᵐ u : Ang, absent s (p+dir u) := by
  let E := {u : Ang | absent s (p+dir u)}
  have hE : MeasurableSet E := (measurableSet_absent s).preimage (continuous_const.add cont_dir).measurable
  have H : 1 ≤ volume.real E := by
    by_contra! hc
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
    obtain ⟨n,_,hn⟩ := hp k 0
    have hle := disk_bound hin hs p (radius_pos n) ((radius_le_one n).trans (by norm_num))
    change frac s (radius n) p ≤ volume.real E at hle
    dsimp [radius] at hn hle; linarith
  apply ae_iff.mpr
  change volume Eᶜ = 0
  rw [measure_compl hE (measure_ne_top _ _),tsub_eq_zero_iff_le,AddCircle.measure_univ,ENNReal.ofReal_one]
  exact (ENNReal.toReal_le_toReal (by simp) (measure_ne_top _ _)).mp (by simpa only [ENNReal.toReal_one, measureReal_def] using H)
end HN.DensityShell
