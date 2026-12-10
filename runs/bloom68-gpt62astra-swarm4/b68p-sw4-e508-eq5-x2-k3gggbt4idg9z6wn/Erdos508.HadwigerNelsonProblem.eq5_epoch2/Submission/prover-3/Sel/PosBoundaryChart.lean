import Submission.Sel.PosBoundaryMarginal

/-! Measurable angular charts, continuous at a prescribed marked pair. -/
namespace HNSel.PosBoundary
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal

lemma phase_arg_unit {z : ℂ} (hz : ‖z‖ = 1) : phase z.arg = z := by
  simpa [phase,hz] using Complex.norm_mul_exp_arg_mul_I z

lemma measurable_sheet (e : Bool) : Measurable (sheet e) := by
  unfold sheet heightSq; simp only [Complex.normSq_apply]; fun_prop

lemma contAt_sheet (e : Bool) {p : ℂ} (hp : p ≠ 0) : ContinuousAt (sheet e) p := by
  have h : Complex.normSq p ≠ 0 := by simpa using hp
  unfold sheet heightSq
  fun_prop (disch := assumption)

lemma sheet_unit (e : Bool) {p : ℂ} (hp : p ≠ 0) (h₂ : ‖p‖ < 2) :
    ‖sheet e p‖ = 1 ∧ ‖p - sheet e p‖ = 1 ∧ sheet e p ≠ p - sheet e p := by
  let d := Complex.normSq p
  have hd : 0 < d := by simpa [d,← Complex.sq_norm] using sq_pos_of_pos (norm_pos_iff.mpr hp)
  have h4 : d < 4 := by dsimp [d]; rw [← Complex.sq_norm]; nlinarith [norm_nonneg p]
  have hh : 0 < heightSq p := by unfold heightSq; change 0 < 1/d-1/4; rw [sub_pos,lt_div_iff₀ hd]; linarith
  have hs := Real.sq_sqrt hh.le
  have hmul : d * (1/4 + Real.sqrt (heightSq p)^2) = 1 := by
    rw [hs]; change d * (1/4 + (1/d-1/4)) = 1; field_simp; ring
  let a : ℂ := 1/2 + (if e then 1 else -1) * (Real.sqrt (heightSq p) : ℂ) * Complex.I
  have h₁ : Complex.normSq a = 1/4 + Real.sqrt (heightSq p)^2 := by
    cases e <;> norm_num [a,Complex.normSq_apply] <;> ring
  have h₂' : Complex.normSq (1-a) = 1/4 + Real.sqrt (heightSq p)^2 := by
    cases e <;> norm_num [a,Complex.normSq_apply, Complex.sub_re, Complex.sub_im] <;> ring
  change ‖p*a‖ = 1 ∧ ‖p-p*a‖ = 1 ∧ p*a ≠ p-p*a
  rw [show p-p*a=p*(1-a) by ring]
  have aux {x : ℂ} (hx : Complex.normSq x = 1/4 + Real.sqrt (heightSq p)^2) : ‖p*x‖ = 1 := by
    have : ‖p*x‖^2 = 1 := by rw [Complex.sq_norm,map_mul,hx]; exact hmul
    nlinarith [norm_nonneg (p*x)]
  refine ⟨aux h₁, aux h₂',fun he => ?_⟩
  have := congrArg Complex.im ((mul_left_cancel₀ hp) he)
  cases e <;> norm_num [a,Complex.sub_im] at this <;> linarith [Real.sqrt_pos.mpr hh]

/-- A globally measurable lift relative to a specified nominal angle, continuous
where the supplied complex point equals the nominal unit point. -/
noncomputable def angLift (a : ℝ) (z : ℂ) := a + (z / phase a).arg

lemma phase_lift {z : ℂ} (a : ℝ) (hz : ‖z‖ = 1) : phase (angLift a z) = z := by
  rw [angLift, phase_add, phase_arg_unit (by rw [norm_div,hz,norm_phase,div_one]),
    mul_comm, div_mul_cancel₀ _ (phase_ne a)]

lemma lift_self (a : ℝ) : angLift a (phase a) = a := by
  simp [angLift, div_self (phase_ne a)]

lemma measurable_lift (a : ℝ) : Measurable (angLift a) := by
  unfold angLift; exact measurable_const.add (Complex.measurable_arg.comp (measurable_id.div_const _))

lemma contAt_lift (a : ℝ) : ContinuousAt (angLift a) (phase a) := by
  unfold angLift
  refine continuousAt_const.add (Complex.continuousAt_arg ?_ |>.comp (continuousAt_id.div_const _))
  rw [div_self (phase_ne a)]; exact Complex.one_mem_slitPlane

/-- Global Borel angle functions near the regular site `p`. Both known nominal
angles are respected, even if an angle is on the ordinary `arg` branch cut. -/
theorem chart_at {p : ℂ} {a d : ℝ} (hu : phase a + phase d = p) (hp : p ≠ 0) (hr : ‖p‖ < 2) :
    ∃ f g : ℂ → ℝ, Measurable f ∧ Measurable g ∧ ContinuousAt f p ∧ ContinuousAt g p ∧
      f p = a ∧ g p = d ∧ ∀ᶠ q in 𝓝 p, phase (f q) + phase (g q) = q ∧ phase (f q) ≠ phase (g q) := by
  obtain ⟨e,he⟩ := one_sheet (u := phase a) hp (norm_phase _) (by rw [← hu,add_sub_cancel_left,norm_phase])
  let U := sheet e
  let V (q : ℂ) := q-U q
  have ha : U p = phase a := he.symm
  have hd : V p = phase d := by dsimp [V]; rw [ha,← hu,add_sub_cancel_left]
  have hV : ContinuousAt V p := continuousAt_id.sub (contAt_sheet e hp)
  refine ⟨angLift a ∘ U,angLift d ∘ V,(measurable_lift _).comp (measurable_sheet e),
    (measurable_lift _).comp (measurable_id.sub (measurable_sheet e)),
    (ha ▸ contAt_lift a).comp (contAt_sheet e hp), (hd ▸ contAt_lift d).comp hV,
    by simp [ha,lift_self], by simp [hd,lift_self],?_⟩
  filter_upwards [eventually_ne_nhds hp, continuous_norm.continuousAt.eventually_lt continuousAt_const hr] with q hq hq'
  obtain ⟨h₁,h₂,h₃⟩ := sheet_unit e hq hq'
  change phase (angLift a (U q)) + phase (angLift d (V q)) = q ∧ _
  simpa [Function.comp_apply,phase_lift a h₁,phase_lift d h₂,U,V] using
    And.intro (show sheet e q + (q-sheet e q) = q by abel) h₃

end HNSel.PosBoundary
