import Submission.HN.HN12.RadonFixed

/-! A pure germ of an independent colour has vanishing mass on appropriately thin annuli. -/

noncomputable section
namespace HNPureGerm
open Set Metric MeasureTheory Function Filter HNFixedRadon
open scoped Topology Real

abbrev D := closedBall (0:ℂ) 1

def oneD : ℂ → ℝ := D.indicator (fun _ => 1)

def zoom (b : ℂ) (ε : ℝ) (z : ℂ) := b + ε • z

def miss (S : Set ℂ) (b : ℂ) (ε : ℝ) : ℂ → ℝ := (D ∩ zoom b ε ⁻¹' Sᶜ).indicator (fun _ => 1)

def hub (b : ℂ) (ε : ℝ) (p : ℝ × ℝ) := b + (((1+ε*p.2):ℝ):ℂ) * cis p.1

def ann (S : Set ℂ) (b : ℂ) (ε : ℝ) (p : ℝ × ℝ) : ℝ := S.indicator (fun _ => 1) (hub b ε p)

lemma int_oneD : Integrable oneD := (integrableOn_const (C:= (1:ℝ)) measure_closedBall_lt_top.ne).integrable_indicator isClosed_closedBall.measurableSet

private lemma int_miss {S : Set ℂ} (hS : MeasurableSet S) (b : ℂ) (ε : ℝ) :
    Integrable (miss S b ε) := by
  classical
  have hm : Measurable (zoom b ε) := by unfold zoom; fun_prop
  exact (integrableOn_const (C:=(1:ℝ)) (measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne)).integrable_indicator
    (isClosed_closedBall.measurableSet.inter (hS.compl.preimage hm))

lemma lower_flat_oneD (p : ℝ × ℝ) (hp : |p.2| ≤ 1/2) : 1 ≤ flat oneD p := by
  let K := Ioc (-1/2:ℝ) (1/2)
  let F := fun s => flatSample (p,s)
  have hF : Continuous F := continuous_flatSample.comp (continuous_const.prodMk continuous_id)
  have hset : K ⊆ F ⁻¹' D := by
    intro s hs
    have hs' : |s| ≤ 1/2 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    change dist _ 0 ≤ 1
    rw [dist_zero_right]
    dsimp only [F, flatSample]
    rw [norm_mul,show ‖cis p.1‖ = 1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
    refine (norm_sub_le ..).trans ?_
    simpa [norm_mul] using ((add_le_add hp hs').trans (by norm_num : (1:ℝ)/2+1/2≤1))
  have hsmall : volume.real K = 1 := by simp [K,measureReal_def,Real.volume_Ioc]; norm_num
  have hfin : volume (F ⁻¹' D) ≠ ⊤ := by
    apply measure_ne_top_of_subset (s:=Icc (-1:ℝ) 1) _ measure_Icc_lt_top.ne
    intro s hs
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, F, flatSample, norm_mul,
      show ‖cis p.1‖=1 from Complex.norm_exp_ofReal_mul_I _, one_mul] at hs
    apply abs_le.mp
    apply le_trans _ hs
    simpa using Complex.abs_im_le_norm ((p.2:ℂ)-Complex.I*(s:ℂ))
  have hid : (fun s => oneD (F s)) = (F ⁻¹' D).indicator (fun _ => (1:ℝ)) := by
    ext s; by_cases hs : F s ∈ D <;> simp [oneD,hs]
  change 1 ≤ ∫ s, oneD (F s)
  rw [hid, integral_indicator_const 1 (hF.measurable isClosed_closedBall.measurableSet),smul_eq_mul,mul_one]
  exact hsmall.symm.le.trans (measureReal_mono hset hfin)

private lemma miss_at_hub {S : Set ℂ} (hi : ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1)
    {b : ℂ} {ε : ℝ} (he : 0 < ε) {p : ℝ × ℝ} (hp : hub b ε p ∈ S) :
    curved ε (miss S b ε) p = curved ε oneD p := by
  apply congrArg (ε⁻¹ * ·); apply integral_congr_ae; apply ae_of_all; intro a
  let z := (((((1+ε*p.2):ℝ):ℂ)*cis p.1) - cis a) / (ε:ℂ)
  change miss S b ε z = oneD z
  have hdiff : hub b ε p - zoom b ε z = cis a := by
    have he' : (ε:ℂ) ≠ 0 := by exact_mod_cast he.ne'
    simp only [hub,zoom,z,Complex.real_smul]; field_simp [he']; ring
  have hz : zoom b ε z ∉ S := fun hs => hi _ hp _ hs (by
    rw [dist_eq_norm,hdiff]; exact Complex.norm_exp_ofReal_mul_I _)
  by_cases h : z ∈ D <;> simp [miss,oneD,h,hz]

private lemma ae_window : ∀ᵐ p ∂HNFixedRadon.cylinder (1/2), |p.2| ≤ 1/2 := by
  have h : ∀ᵐ p : ℝ × ℝ ∂HNFixedRadon.cylinder (1/2), p.2 ∈ Icc (-(1/2)) (1/2) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [h] with _ hp using abs_le.mpr hp

private lemma ann_integrable {S : Set ℂ} (hS : MeasurableSet S) (b : ℂ) (ε : ℝ) :
    Integrable (ann S b ε) (HNFixedRadon.cylinder (1/2)) := by
  have hm : Measurable (hub b ε) := by unfold hub cis; fun_prop
  apply Integrable.of_bound ((measurable_const.indicator hS).comp hm).aestronglyMeasurable 1
  apply ae_of_all; intro p; by_cases hp : hub b ε p ∈ S <;> simp [hp]

/-- The total mass of an independent hue on a thin annulus is bounded by the
missed mass in a rescaled disk and an error *independent* of the input hue. -/
theorem ann_bound {S : Set ℂ} (hS : MeasurableSet S) (hi : ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1)
    (b : ℂ) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    (∫ p, ann S b ε p ∂HNFixedRadon.cylinder (1/2)) ≤
      (∫ p, |curved ε oneD p - flat oneD p| ∂HNFixedRadon.cylinder (1/2)) + (4 * π) * ∫ z, |miss S b ε z| := by
  have hsm : ε * (1 / 2) ≤ 1 / 2 := by linarith
  have hI := (integrable_curved he hsm int_oneD).sub (integrable_flat (1/2) int_oneD)
  change Integrable (fun p => curved ε oneD p - flat oneD p) _ at hI
  have hM := integrable_curved he hsm (int_miss hS b ε)
  apply le_trans _ (add_le_add le_rfl (integral_abs_curved_le he hsm (int_miss hS b ε)))
  rw [← integral_add hI.abs hM.abs]
  apply integral_mono_ae (ann_integrable hS b ε) (hI.abs.add hM.abs)
  filter_upwards [ae_window] with p hp
  change ann S b ε p ≤ |curved ε oneD p - flat oneD p| + |curved ε (miss S b ε) p|
  by_cases hs : hub b ε p ∈ S
  · rw [ann,indicator_of_mem hs,miss_at_hub hi he hs]
    have hl := lower_flat_oneD p hp
    linarith only [hl,neg_le_abs (curved ε oneD p - flat oneD p), le_abs_self (curved ε oneD p)]
  · rw [ann,indicator_of_notMem hs]; positivity

private lemma abs_miss (S : Set ℂ) (x : ℂ) (r : ℝ) (z : ℂ) : |miss S x r z| = miss S x r z := by
  exact abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)

private lemma int_abs_miss {S : Set ℂ} (hm : MeasurableSet S) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ z, |miss S x r z|) = π * (volume (Sᶜ ∩ closedBall x r) / volume (closedBall x r)).toReal := by
  have hzm : Measurable (zoom x r) := by unfold zoom; fun_prop
  have hB : zoom x r ⁻¹' closedBall x r = D := by
    ext z
    simp only [zoom, mem_preimage,mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero,norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_iff_le_one_right hr
  have hZ (T : Set ℂ) : volume (zoom x r ⁻¹' T) = ENNReal.ofReal (r^2)⁻¹ * volume T := by
    change volume ((r • · : ℂ → ℂ) ⁻¹' ((x+·) ⁻¹' T)) = _
    rw [Measure.addHaar_preimage_smul volume hr.ne', measure_preimage_add,
      Complex.finrank_real_complex, abs_of_nonneg (by positivity)]
  simp_rw [abs_miss]
  unfold D at hB
  rw [miss,integral_indicator_const 1 (isClosed_closedBall.measurableSet.inter (hm.compl.preimage hzm)),
    smul_eq_mul,mul_one,measureReal_def,← hB,Set.inter_comm,← preimage_inter,hZ,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_div,Complex.volume_closedBall]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,ENNReal.coe_toReal,NNReal.coe_real_pi]
  field_simp [Real.pi_ne_zero, hr.ne']

private theorem ae_tendsto_miss {S : Set ℂ} (hm : MeasurableSet S) :
    ∀ᵐ x ∂volume, x ∈ S → Tendsto (fun r => ∫ z, |miss S x r z|) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hm.compl] with x hx hS
  rw [indicator_of_notMem (notMem_compl_iff.mpr hS)] at hx
  have h := (ENNReal.tendsto_toReal (a:=0) (by simp)).comp hx
  have h' := tendsto_const_nhds (x:=π) |>.mul h
  simp only [ENNReal.toReal_zero, mul_zero] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (int_abs_miss hm x hr).symm

/-- Every essential germ of `S` can be zoomed, with moving center, to disks
asymptotically pure in `S`, with a radius in `(0,1]` at every step. -/
theorem exists_pure_zoom {S : Set ℂ} (hm : MeasurableSet S) {x : ℂ}
    (hx : ∀ ρ > 0, 0 < volume (S ∩ ball x ρ)) :
    ∃ (b : ℕ → ℂ) (ε : ℕ → ℝ), Tendsto b atTop (𝓝 x) ∧ (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
      Tendsto ε atTop (𝓝[>] 0) ∧ Tendsto (fun n => ∫ z, |miss S (b n) (ε n) z|) atTop (𝓝 0) := by
  let d := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hdt : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have chooseB (n : ℕ) : ∃ b : ℂ, dist b x < d n ∧
      Tendsto (fun r => ∫ z, |miss S b r z|) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨b,⟨hb,hdist⟩,hb'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hx _ (hd n)).ne'
      (ae_restrict_of_ae (ae_tendsto_miss hm))
    exact ⟨b, hdist, hb' hb⟩
  choose b hbd hbt using chooseB
  have chooseE (n : ℕ) : ∃ r : ℝ, (0 < r ∧ r < d n) ∧ (∫ z, |miss S (b n) r z|) < d n := by
    have hg : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (d n) := Ioo_mem_nhdsGT (hd n)
    exact (Filter.Eventually.and hg ((hbt n).eventually_lt_const (hd n))).exists
  choose ε hem hn using chooseE
  have hε := squeeze_zero (fun n => (hem n).1.le) (fun n => (hem n).2.le) hdt
  refine ⟨b, ε, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => (hbd n).le) hdt),
    fun n => ⟨(hem n).1,(hem n).2.le.trans ?_⟩, tendsto_nhdsWithin_iff.mpr ⟨hε,.of_forall fun n => (hem n).1⟩,
    squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => (hn n).le) hdt⟩
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])

/-- The annular trace of an independent hue omits that hue along appropriately chosen
physical annuli at any root in its essential closure. The angular law is a full radian
turn times the fixed radial window `[-1/2,1/2]`. -/
theorem exists_missing_ann {S : Set ℂ} (hm : MeasurableSet S) (hi : ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) {x : ℂ}
    (hx : ∀ ρ > 0, 0 < volume (S ∩ ball x ρ)) :
    ∃ (b : ℕ → ℂ) (ε : ℕ → ℝ), Tendsto b atTop (𝓝 x) ∧ (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
      Tendsto ε atTop (𝓝[>] 0) ∧
      Tendsto (fun n => ∫ p, ann S (b n) (ε n) p ∂HNFixedRadon.cylinder (1/2)) atTop (𝓝 0) := by
  obtain ⟨b,ε,hb,he,het,hm'⟩ := exists_pure_zoom hm hx
  refine ⟨b,ε,hb,he,het,?_⟩
  have h' := ((tendsto_integral_abs_curved_sub_flat (1/2) int_oneD).comp het).add (hm'.const_mul (4*π))
  simp only [mul_zero,add_zero] at h'
  exact squeeze_zero (fun n => integral_nonneg fun _ => indicator_nonneg (s:=S) (fun _ _ => zero_le_one) _)
    (fun n => ann_bound hm hi _ (he n).1 (he n).2) h'

end HNPureGerm
