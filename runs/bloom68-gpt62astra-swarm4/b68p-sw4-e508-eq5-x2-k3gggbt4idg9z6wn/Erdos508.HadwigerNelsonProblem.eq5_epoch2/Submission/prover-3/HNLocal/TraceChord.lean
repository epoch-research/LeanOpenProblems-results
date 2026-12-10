import Submission.HNLocal.TraceLists
import Submission.HNLocal.TracePull

namespace HNLocal.Trace
open Set MeasureTheory Filter Metric Complex
open scoped ENNReal Topology

/-- One unit summand of `w` has this angle. For smoothness, evaluate in coordinates
where the nominal `w` is off the logarithm slit. -/
noncomputable def plusSheet (w : ℂ) : ℝ := w.arg + Real.arccos (‖w‖ / 2)

@[simp] theorem phase_ne_zero (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _

theorem plusSheet_chord (w : ℂ) (hw : ‖w‖ ≤ 2) : ‖w - phase (plusSheet w)‖ = 1 := by
  let θ := Real.arccos (‖w‖ / 2)
  have hcos : Real.cos θ = ‖w‖ / 2 := Real.cos_arccos (by linarith [norm_nonneg w]) (by linarith)
  have hw' : phase w.arg * (‖w‖:ℂ) = w := by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I _
  have hrewrite : w - phase (plusSheet w) = phase w.arg * ((‖w‖:ℂ) - phase θ) := by
    unfold plusSheet; rw [phase_add, mul_sub, hw']
  rw [hrewrite, norm_mul, norm_phase, one_mul]
  have hs : ‖(‖w‖:ℂ) - phase θ‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w), norm_phase]
    simp [phase, hcos]; ring
  nlinarith [norm_nonneg ((‖w‖:ℂ) - phase θ)]

theorem plusSheet_contDiffAt {w : ℂ} (hsl : w ∈ Complex.slitPlane) (hpos : w ≠ 0) (hsmall : ‖w‖ < 2) :
    ContDiffAt ℝ 1 plusSheet w := by
  have hl : ContDiffAt ℝ 1 Complex.log w := (Complex.contDiffAt_log hsl).restrict_scalars ℝ
  have ha : ContDiffAt ℝ 1 Complex.arg w := by
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using Complex.imCLM.contDiff.contDiffAt.comp w hl
  apply ha.add
  have hh : ContDiffAt ℝ 1 (fun v : ℂ => ‖v‖ / 2) w := (contDiffAt_norm ℝ hpos).div_const _
  exact (Real.contDiffAt_arccos (by linarith [norm_nonneg w]) (by linarith)).comp w hh

@[simp] theorem plusSheet_one : plusSheet 1 = step := by
  simp only [plusSheet, Complex.arg_one, zero_add, norm_one]
  rw [← Real.cos_pi_div_three]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

private noncomputable def rel (q : ℂ × ℝ) : ℂ := 1 + q.1 / phase q.2

/-- Corrected angle relative to the nominal slot rotation. The actual second angle is
`chordMap (x-y,t) + step`; at equal centers `chordMap (0,t) = t`. -/
noncomputable def chordMap (q : ℂ × ℝ) : ℝ := q.2 + plusSheet (rel q) - step

@[simp] theorem chordMap_zero (t : ℝ) : chordMap (0,t) = t := by simp [chordMap, rel]

theorem chordMap_contDiffAt (t : ℝ) : ContDiffAt ℝ 1 chordMap (0,t) := by
  have hphase : ContDiffAt ℝ 1 (fun q : ℂ × ℝ => phase q.2) (0,t) :=
    (contDiff_phase.of_le (by simp)).contDiffAt.comp _ contDiffAt_snd
  have hinv : ContDiffAt ℝ 1 (fun q : ℂ × ℝ => (phase q.2)⁻¹) (0,t) :=
    (contDiffAt_inv ℝ (phase_ne_zero t)).comp (f := fun q : ℂ × ℝ => phase q.2) ((0:ℂ),t) hphase
  have hrel : ContDiffAt ℝ 1 rel (0,t) := by
    unfold rel; simp_rw [div_eq_mul_inv]; exact contDiffAt_const.add (contDiffAt_fst.mul hinv)
  have hr : rel (0,t) = 1 := by simp [rel]
  have hS : ContDiffAt ℝ 1 plusSheet (rel (0,t)) := by
    rw [hr]; apply plusSheet_contDiffAt <;> norm_num
  exact (contDiffAt_snd.add (hS.comp _ hrel)).sub contDiffAt_const

theorem chordMap_distance (x y : ℂ) (h : ‖x-y‖ ≤ 1) (t : ℝ) :
    dist (x + phase t) (y + phase (chordMap (x-y,t) + step)) = 1 := by
  let w := rel (x-y,t)
  have hre : ‖w‖ ≤ 2 := calc
    ‖w‖ ≤ ‖(1:ℂ)‖ + ‖(x-y)/phase t‖ := norm_add_le ..
    _ ≤ 2 := by simp; linarith
  have hh : (x + phase t) - (y + phase (chordMap (x-y,t)+step)) = phase t * (w - phase (plusSheet w)) := by
    simp only [chordMap, sub_add_cancel, phase_add]
    change x + phase t - (y + phase t * phase (plusSheet w)) = phase t * (w - phase (plusSheet w))
    dsimp only [w,rel,Prod.fst,Prod.snd]
    field_simp; ring
  rw [dist_eq_norm, hh, norm_mul, norm_phase, plusSheet_chord _ hre, one_mul]

/-- Two independently moved centers give an exact chord with both underlying nominal
angles in any prescribed positive-measure compact set, for all sufficiently small gaps. -/
theorem eventually_chord_overlap {K : Set ℝ} (hK : IsCompact K) (hpos : 0 < volume K) :
    ∀ᶠ d : ℂ in 𝓝 0, 0 < volume (K ∩ ((fun t => chordMap (d,t)) ⁻¹' K)) := by
  obtain ⟨a,ha⟩ := hK.bddBelow
  obtain ⟨b,hb⟩ := hK.bddAbove
  apply pull_overlap (a := a) (b := b) (fun t _ => chordMap_contDiffAt t) _ hK
    (fun t ht => ⟨ha ht,hb ht⟩) (fun t _ => chordMap_zero t) hpos
  intro t _; simp only [chordMap_zero]; exact hasDerivAt_id t

end HNLocal.Trace
