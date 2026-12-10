import Submission.HN.HNDraft.FlatConverge
import Submission.HN.HNDraft.ProfileCycle

/-! Disk-partition compactness and physical realization for the cycle theorem. -/
namespace HNPhysical
open HNProfile HNFlat MeasureTheory Set Metric Filter
open scoped Topology ENNReal
noncomputable section

/-- Five disk weights on the physical blow-up plane, in a globally Borel
representative, allowing a fractional partition at the weak limit. -/
structure Partition where
  f : Fin 5 → ℂ → ℝ
  bdd : ∀ i, BddDisk (f i)
  total : ∀ᵐ z ∂Bμ, ∑ i, f i z = 1

def partitionData : Data Partition ℝ where
  m p i := (∫ z, p.f i z ∂Bμ) / Real.pi
  score p i j := HNFlat.score (p.f i) (p.f j)
  sym _ _ _ := score_sym ..

def W (p : ℕ → Partition) (q : Partition) := ∀ i, Tests Bμ (fun n ↦ (p n).f i) (q.f i)

theorem exists_borel_disk {f : ℂ → ℝ} (h : UnitMass Bμ f) : ∃ g, BddDisk g ∧ f =ᵐ[Bμ] g := by
  let z := h.meas.mk f
  let g := B.indicator fun x ↦ max 0 (min 1 (z x))
  have hm : Measurable z := h.meas.measurable_mk
  refine ⟨g,⟨(measurable_const.max (measurable_const.min hm)).indicator meas_B,?_,?_⟩,?_⟩
  · intro x
    by_cases hx : x ∈ B
    · simp only [g,indicator_of_mem hx,mem_Icc]; exact ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
    · simp [g,hx]
  · intro x hx; simp [g,hx]
  · filter_upwards [h.meas.ae_eq_mk,h.range,ae_restrict_mem (μ := volume) meas_B] with x h1 h2 h3
    simp [g,h3,z,← h1,min_eq_right h2.2,max_eq_right h2.1]

theorem compact_profiles (p : ℕ → Partition) : ∃ q φ, StrictMono φ ∧ W (p ∘ φ) q := by
  have hf i n := ((p n).bdd i).unitMass
  obtain ⟨φ,hφ,g,hg⟩ := exists_tests_subseq (I := Fin 5) (fun _ ↦ ℂ) (fun _ ↦ Bμ)
    (fun i n ↦ (p n).f i) hf
  choose g' hb hgg using fun i ↦ exists_borel_disk (hg i).1
  have tot := sum_eq_one_of_tests (fun i n ↦ hf i (φ n)) (fun i ↦ (hg i).1)
    (fun i ↦ (hg i).2) (fun n ↦ (p (φ n)).total)
  have H : ∀ᵐ z ∂Bμ, ∀ i, g i z = g' i z := Filter.eventually_all.mpr hgg
  refine ⟨⟨g',hb,?_⟩,φ,hφ,?_⟩
  · filter_upwards [tot,H] with z ht hz; simpa only [← hz] using ht
  · intro i w hw
    have h := (hg i).2 w hw
    have e : (∫ z, g i z * w z ∂Bμ) = ∫ z, g' i z * w z ∂Bμ :=
      integral_congr_ae ((hgg i).mul (ae_eq_refl w))
    rwa [e] at h

theorem limits {p : ℕ → Partition} {q : Partition} (h : W p q) : partitionData.Limit ang p q := by
  constructor
  · intro i
    have h0 := h i (fun _ ↦ 1) (integrable_const (1:ℝ))
    simp only [mul_one] at h0
    exact h0.div_const _
  · intro i j
    exact score_inMeasure (fun n ↦ (p n).bdd i) (fun n ↦ (p n).bdd j) (q.bdd i) (q.bdd j) (h i) (h j)

/-- Translation continuity of a bounded measurable field against a signed
integrable density, via the continuous action on the density in `L¹`. -/
theorem continuous_translate {g w : ℂ → ℝ} (hg : MemLp g ∞ volume) (hw : Integrable w volume) :
    Continuous fun x : ℂ ↦ ∫ z, g (x+z)*w z := by
  have hρ := memLp_one_iff_integrable.mpr hw
  let T (x : ℂ) : Lp ℝ 1 (volume : Measure ℂ) := DomAddAct.mk (-x) +ᵥ hρ.toLp w
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hT : Continuous T := (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const
  have hrep (x : ℂ) : ⇑(T x) =ᵐ[volume] fun z ↦ w (-x+z) := by
    dsimp only [T]; rw [DomAddAct.mk_vadd_toLp]; exact MemLp.coeFn_toLp _
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure ℂ) ∞ 1 (hg.toLp g)
  refine (P.continuous.comp hT).congr fun x ↦ ?_
  change P (T x) = _
  dsimp only [P]
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  calc _ = ∫ z, g z * w (-x+z) := integral_congr_ae (hg.coeFn_toLp.mul (hrep x))
       _ = _ := by simpa only [neg_add_cancel_left] using
            (integral_add_left_eq_self (μ := volume) (fun z ↦ g z * w (-x+z)) x).symm

def zoom (x : ℂ) (r : ℝ) (z : ℂ) : ℂ := x + r • z

def field (S : Set ℂ) (r : ℝ) (x : ℂ) : ℂ → ℝ :=
  B.indicator (fun z ↦ S.indicator (fun _ ↦ (1:ℝ)) (zoom x r z))

lemma field_bdd {S : Set ℂ} (hm : MeasurableSet S) (r : ℝ) (x : ℂ) : BddDisk (field S r x) := by
  classical
  have hzm : Measurable (zoom x r) := by unfold zoom; fun_prop
  refine ⟨((measurable_const.indicator hm).comp hzm).indicator meas_B,?_,?_⟩
  · intro z
    by_cases h : z ∈ B <;> by_cases h' : zoom x r z ∈ S <;> simp [field,h,h']
  · intro z hz; simp [field,hz]

lemma zoom_qmp (x : ℂ) {r : ℝ} (hr : r ≠ 0) : Measure.QuasiMeasurePreserving (zoom x r) volume volume :=
  (measurePreserving_add_left volume x).quasiMeasurePreserving.comp (Measure.quasiMeasurePreserving_smul volume hr)

lemma indicator_total {S : Fin 5 → Set ℂ} {z : ℂ} (h : ∃! i, z ∈ S i) :
    ∑ i, (S i).indicator (fun _ ↦ (1:ℝ)) z = 1 := by
  classical
  obtain ⟨i,hi,hu⟩ := h
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hj; exact indicator_of_notMem (fun hz ↦ hj (hu j hz)) _
  · simp

def partPos (S : Fin 5 → Set ℂ) (hm : ∀ i, MeasurableSet (S i))
    (hc : ∀ᵐ z ∂volume, ∃! i, z ∈ S i) (r : ℝ) (hr : 0 < r) (x : ℂ) : Partition where
  f i := field (S i) r x
  bdd i := field_bdd (hm i) r x
  total := by
    have h := (zoom_qmp x hr.ne').tendsto_ae hc
    filter_upwards [ae_restrict_of_ae (s := B) h, ae_restrict_mem (μ := volume) meas_B] with z hz hzB
    simpa only [field,indicator_of_mem hzB] using indicator_total hz

def partAt (S : Fin 5 → Set ℂ) (hm : ∀ i, MeasurableSet (S i))
    (hc : ∀ᵐ z ∂volume, ∃! i, z ∈ S i) (r : ℝ) (x : ℂ) : Partition :=
  if hr : 0<r then partPos S hm hc r hr x else partPos S hm hc 1 zero_lt_one x

lemma field_mass {S : Set ℂ} (hm : MeasurableSet S) (x : ℂ) {r : ℝ} (hr : 0<r) :
    (∫ z, field S r x z ∂Bμ) / Real.pi = HNWidth.mass S x r := by
  have hzm : Measurable (zoom x r) := by unfold zoom; fun_prop
  have hI : (∫ z, field S r x z ∂Bμ) = Bμ.real (zoom x r ⁻¹' S) := by
    rw [← integral_indicator_one (hm.preimage hzm)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) meas_B] with z hz
    by_cases h : zoom x r z ∈ S <;> simp [field, hz, mem_preimage, h]
  have hB : zoom x r ⁻¹' closedBall x r = B := by
    ext z
    simp only [zoom,B,mem_preimage,mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr]
    exact mul_le_iff_le_one_right hr
  have hZ (T : Set ℂ) : volume (zoom x r ⁻¹' T) = ENNReal.ofReal (r^2)⁻¹ * volume T := by
    change volume ((r • · : ℂ → ℂ) ⁻¹' ((x+·) ⁻¹' T)) = _
    rw [Measure.addHaar_preimage_smul volume hr.ne', measure_preimage_add,
      Complex.finrank_real_complex, abs_of_nonneg (by positivity)]
  rw [hI, Bμ, measureReal_def, Measure.restrict_apply (hm.preimage hzm), ←hB, ←preimage_inter, hZ,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), HNWidth.mass,
      HNMesh.closedBall_real x hr.le, measureReal_def]
  ring

/-- At a fixed positive radius, translating the disk center gives a weakly
continuous physical profile, even for completely irregular color boundaries. -/
lemma fixed_field {S : Set ℂ} (hm : MeasurableSet S) (r : ℝ) (hr : 0 < r) (a : ℕ → ℂ) (x : ℂ)
    (hx : Tendsto a atTop (𝓝 x)) : Tests Bμ (fun n ↦ field S r (a n)) (field S r x) := by
  classical
  intro w hw
  let w' := B.indicator w
  have hw' : Integrable w' := (show IntegrableOn w B volume from hw).integrable_indicator meas_B
  let H (z : ℂ) := S.indicator (fun _ ↦ (1:ℝ)) (r • z)
  have hH : MemLp H ∞ volume := by
    apply memLp_top_of_bound (((measurable_const.indicator hm).comp (measurable_const_smul r)).aestronglyMeasurable) 1
    exact ae_of_all _ fun z ↦ by
      dsimp only [Function.comp_apply]
      by_cases h : r • z ∈ S
      · rw [indicator_of_mem h]; norm_num
      · rw [indicator_of_notMem h]; norm_num
  have e (p : ℂ) : (∫ z, field S r p z * w z ∂Bμ) = ∫ z, H (r⁻¹ • p + z) * w' z := by
    calc _ = ∫ z in B, H (r⁻¹ • p + z) * w z := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem (μ := volume) meas_B] with z hz
            simp only [field,indicator_of_mem hz,H,zoom,smul_add,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
         _ = ∫ z, B.indicator (fun z ↦ H (r⁻¹ • p+z) * w z) z := (integral_indicator meas_B).symm
         _ = _ := integral_congr_ae (ae_of_all _ fun _ ↦ Set.indicator_mul_right ..)
  simp_rw [e]
  exact (continuous_translate hH hw').continuousAt.tendsto.comp (tendsto_const_nhds.smul hx)

/-- Physical contact cycle from exact connectivity of the positive profile
graph. The field sequence here is the actual indicator pulled back by
`z ↦ a n + r n • z` on the unit disk, not arbitrary profile data. -/
theorem physical_cycle (hconn : partitionData.PositiveConnected ang)
    (S : Fin 5 → Set ℂ) (hm : ∀ i, MeasurableSet (S i)) (hi : ∀ i, HNWidth.UnitIndependent (S i))
    (hc : ∀ᵐ z ∂volume, ∃! i, z ∈ S i) {err : ℝ} (he : 0<err) :
    ∃ t>0, ∃ r : ℕ → ℝ, ∃ a : ℕ → ℂ, ∃ x ∈ HNMesh.Q, ∃ q : Partition,
      (∀ n, 0<r n) ∧ Tendsto r atTop (𝓝[>] 0) ∧ (∀ n, a n ∈ HNMesh.Q) ∧ Tendsto a atTop (𝓝 x) ∧
      (∀ i, Tests Bμ (fun n ↦ field (S i) (r n) (a n)) (q.f i)) ∧
      ¬(partitionData.robust ang q t err).IsAcyclic := by
  have hexis := partitionData.exists_tangent_cycle ang W compact_profiles (fun _ _ ↦ limits)
    (fun p i j ↦ (measurable_score (p.bdd i).meas (p.bdd j).meas).aemeasurable) hconn S
    (fun i ↦ (hm i).nullMeasurableSet) hi (hc.mono fun _ h ↦ h.exists) (partAt S hm hc)
    (fun r hr x i ↦ (show partitionData.m (partAt S hm hc r x) i = HNWidth.mass (S i) x r by
      simpa [partitionData,partAt,hr,partPos] using field_mass (hm i) x hr))
    (fun r hr a x _ hx i ↦ (show Tests Bμ _ _ by
      simpa only [Function.comp_apply, partAt, dif_pos hr, partPos] using fixed_field (hm i) r hr a x hx)) he
  obtain ⟨t,ht,r,a,x,hx,q,hr,hr',ha,ha',hw,hn⟩ := hexis
  exact ⟨t,ht,r,a,x,hx,q,hr,hr',ha,ha',fun i ↦ by simpa only [partAt,dif_pos (hr _),partPos] using hw i,hn⟩

end
end HNPhysical
