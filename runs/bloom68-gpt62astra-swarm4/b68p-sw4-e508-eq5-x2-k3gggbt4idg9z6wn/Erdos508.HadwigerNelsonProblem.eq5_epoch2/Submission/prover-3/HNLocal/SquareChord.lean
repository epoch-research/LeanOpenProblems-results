import Submission.HNLocal.SquareSupport
import Submission.HNLocal.TraceChord

/-! Local angular perturbation at **unit**, not coincident, nominal center displacements.
The non-parallel half-chart is chosen after picking a support point in the test set. -/
namespace HNLocal.Square
open Set MeasureTheory Filter Metric Complex HNLocal.Trace
open scoped ENNReal Topology

/-- Relative sum in the frame of the first test direction. -/
private noncomputable def rel (q : ℂ × ℝ) : ℂ := 1 + q.1 / phase q.2

/-- A solution angle for the second test direction. It agrees with `t` in an open nominal
half-chart (the other half is handled by changing sign and exchanging endpoints). -/
private noncomputable def fixAngle (q : ℂ × ℝ) : ℝ := q.2 + plusSheet (rel q)

private theorem rel_smooth (q : ℂ × ℝ) : ContDiffAt ℝ 1 rel q := by
  have hphase : ContDiffAt ℝ 1 (fun u : ℂ × ℝ => phase u.2) q :=
    (contDiff_phase.of_le (by simp)).contDiffAt.comp _ contDiffAt_snd
  have hi : ContDiffAt ℝ 1 (fun u : ℂ × ℝ => (phase u.2)⁻¹) q :=
    (contDiffAt_inv ℝ (phase_ne_zero _)).comp (f := fun u : ℂ × ℝ => phase u.2) q hphase
  unfold rel; simp_rw [div_eq_mul_inv]; exact contDiffAt_const.add (contDiffAt_fst.mul hi)

private theorem nominal_sheet {v : ℂ} (hv : ‖v‖ = 1) (him : v.im < 0) :
    ContDiffAt ℝ 1 plusSheet (1+v) ∧ ‖1+v‖ < 2 ∧ plusSheet (1+v) = 0 := by
  have ha : |v.re| < 1 := (Complex.abs_re_lt_norm.2 him.ne).trans_eq hv
  obtain ⟨hl,hr⟩ := abs_lt.mp ha
  have hsq : ‖1+v‖ ^ 2 = 2 + 2*v.re := by
    rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm v, hv]; simp; ring
  have hpos : 0 < ‖1+v‖ := norm_pos_iff.mpr (by
    intro he; have hh := congrArg Complex.im he; simp at hh; linarith)
  have hsmall : ‖1+v‖ < 2 := by nlinarith
  have hsl : (1+v) ∈ Complex.slitPlane := Or.inl (by simp; linarith)
  have hcos : Real.cos (1+v).arg = ‖1+v‖ / 2 := by
    rw [Complex.cos_arg (norm_pos_iff.mp hpos)]
    apply (div_eq_iff hpos.ne').2; simp; linarith
  have hn : (1+v).arg < 0 := Complex.arg_neg_iff.2 (by simpa using him)
  refine ⟨plusSheet_contDiffAt hsl (norm_pos_iff.mp hpos) hsmall,hsmall,?_⟩
  rw [plusSheet, ← hcos, ← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith [Complex.neg_pi_lt_arg (1+v)])]
  ring

private theorem nominal {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : (z/phase t).im < 0) :
    ContDiffAt ℝ 1 fixAngle (z,t) ∧ ‖rel (z,t)‖ < 2 ∧ fixAngle (z,t) = t := by
  obtain ⟨hc,hn,h0⟩ := nominal_sheet (v := z/phase t) (by simp [hz]) ht
  exact ⟨contDiffAt_snd.add (hc.comp (f := rel) (z,t) (rel_smooth _)),hn,by simp [fixAngle,rel,h0]⟩

private theorem regular_half (z : ℂ) : IsOpen {t : ℝ | (z/phase t).im < 0} :=
  isOpen_lt (Complex.continuous_im.comp (continuous_const.div continuous_phase phase_ne_zero)) continuous_const

private theorem nominal_derivative {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : (z/phase t).im < 0) :
    HasDerivAt (fun s => fixAngle (z,s)) 1 t := by
  have he : (fun s => fixAngle (z,s)) =ᶠ[𝓝 t] id := by
    filter_upwards [(regular_half z).mem_nhds ht] with s hs
    exact (nominal hz hs).2.2
  exact he.hasDerivAt_iff.2 (hasDerivAt_id t)

private theorem corrected_norm (d : ℂ) (t : ℝ) (h : ‖rel (d,t)‖ ≤ 2) :
    ‖d + phase t - phase (fixAngle (d,t))‖ = 1 := by
  have he : d + phase t - phase (fixAngle (d,t)) = phase t * (rel (d,t) - phase (plusSheet (rel (d,t)))) := by
    rw [fixAngle, phase_add, mul_sub]; unfold rel; dsimp only; field_simp; ring
  rw [he, norm_mul, norm_phase, one_mul, plusSheet_chord _ h]

/-- A half-chart containing a support direction of `E` gives an exact chord for *every*
nearby displacement. Inner regularity is used inside the half-chart, not on its boundary. -/
private theorem chord_near_neg {E : Set ℝ} (hm : MeasurableSet E) {z : ℂ} (hz : ‖z‖ = 1)
    {b : ℝ} (hb : b ∈ ess E) (hdir : (z/phase b).im < 0) :
    ∀ᶠ d in 𝓝 z, ∃ t ∈ E, ∃ t' ∈ E, ‖d + phase t - phase t'‖ = 1 := by
  obtain ⟨a,c,_,hnb,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds ((regular_half z).mem_nhds hdir)
  have hp := (Measure.mem_support_iff_forall b).mp hb _ hnb
  rw [Measure.restrict_apply measurableSet_Icc] at hp
  obtain ⟨K,hKs,hK,hpos⟩ := (measurableSet_Icc.inter hm).exists_lt_isCompact hp
  have hI : K ⊆ Icc a c := hKs.trans inter_subset_left
  have hKE : K ⊆ E := hKs.trans inter_subset_right
  have hn : ∀ᶠ d in 𝓝 z, ∀ t ∈ K, ‖rel (d,t)‖ < 2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro t ht
    exact (rel_smooth (z,t)).continuousAt.norm.eventually_lt continuousAt_const (nominal hz (hsub (hI ht))).2.1
  have hov := pull_overlap (F := fixAngle) (fun t ht => (nominal hz (hsub ht)).1)
    (fun t ht => nominal_derivative hz (hsub ht)) hK hI (fun t ht => (nominal hz (hsub (hI ht))).2.2) hpos
  filter_upwards [hov,hn] with d hd hnorm
  obtain ⟨t,ht,ht'⟩ := nonempty_of_measure_ne_zero hd.ne'
  exact ⟨t,hKE ht,_,hKE ht',corrected_norm d t (hnorm t ht).le⟩

/-- Almost every test direction is non-parallel to a given nominal unit displacement. -/
private theorem ae_nonparallel {z : ℂ} (hz : ‖z‖ = 1) : ∀ᵐ t : ℝ, (z/phase t).im ≠ 0 := by
  have harg : phase z.arg = z := by simpa [phase,hz] using Complex.norm_mul_exp_arg_mul_I z
  have hdiv (t : ℝ) : z/phase t = phase (z.arg - t) := by
    apply (div_eq_iff (phase_ne_zero t)).2
    rw [← phase_add,sub_add_cancel,harg]
  have hc : (range fun k : ℤ => z.arg - (k : ℝ) * Real.pi).Countable := countable_range _
  filter_upwards [hc.ae_notMem (μ := volume)] with t ht him
  have hs : Real.sin (z.arg-t) = 0 := by
    rwa [hdiv, phase, Complex.exp_ofReal_mul_I_im] at him
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hs
  exact ht ⟨k,by linarith⟩

/-- Angular Steinhaus-type chord lemma: if a measurable angular set has positive measure,
its two copies around centers of *any displacement sufficiently near* the given unit vector
contain points at distance exactly one. No pointwise values on a prescribed null chord are used. -/
theorem chord_near_unit {E : Set ℝ} (hm : MeasurableSet E) (hp : 0 < volume E)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∀ᶠ d in 𝓝 z, ∃ t ∈ E, ∃ t' ∈ E, ‖d + phase t - phase t'‖ = 1 := by
  have hg : ∀ᵐ b ∂volume.restrict E, b ∈ ess E ∧ (z/phase b).im ≠ 0 :=
    (show ∀ᵐ b ∂volume.restrict E, b ∈ ess E from (volume.restrict E).support_mem_ae).and
      (ae_restrict_of_ae (ae_nonparallel hz))
  obtain ⟨b,_,hb,ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne' hg
  rcases lt_or_gt_of_ne ht with hn|hp'
  · exact chord_near_neg hm hz hb hn
  · have hh := chord_near_neg hm (z := -z) (by simpa) hb (by simp [neg_div,hp'])
    filter_upwards [(continuous_neg.tendsto z).eventually hh] with d ⟨s,hs,t,ht',hn⟩
    refine ⟨t,ht',s,hs,?_⟩
    rw [show d + phase t - phase s = -(-d + phase s - phase t) by ring,norm_neg]; exact hn

end HNLocal.Square
