import Mathlib
import Submission.R5Obstruction

/-! # Local sections for sums of two unit complex numbers

`circleLift v w e` follows the solution through `v` when the second circle's centre
moves from `w` to `w + e`. The choice of sheet is made *once*, at `w`, not at the
moving centre. The function is total and Borel; only local continuity is asserted.
No coloring or measure-theoretic lifting hypothesis is assumed. -/

noncomputable section
open ComplexConjugate Filter Topology

namespace R5Geometry

/-- The two unit circles meet transversely on this open set of centres. -/
def Regular (z : ℂ) : Prop := 0 < ‖z‖ ∧ ‖z‖ < 2

theorem isOpen_regular : IsOpen {z | Regular z} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private def height (z : ℂ) : ℝ := Real.sqrt (1 / ‖z‖ ^ 2 - 1 / 4)

/-- The algebraic branch with sheet sign `σ` (to give intersections, use `σ = ±1`). -/
def branch (σ : ℝ) (z : ℂ) : ℂ := z * Complex.mk (1/2) (σ * height z)

theorem branch_formula (σ : ℝ) (z : ℂ) :
    branch σ z = z/2 + Complex.I * z * (σ : ℂ) * (Real.sqrt (1 / ‖z‖^2 - 1/4) : ℝ) := by
  rw [branch, Complex.mk_eq_add_mul_I, height]; push_cast; ring

private theorem sub_branch (σ : ℝ) (z : ℂ) : z - branch σ z = branch (-σ) z := by
  rw [branch_formula, branch_formula]; push_cast; ring

private theorem norm_branch {σ : ℝ} (hσ : σ ^ 2 = 1) {z : ℂ} (h : Regular z) :
    ‖branch σ z‖ = 1 := by
  have hp : 0 < ‖z‖ ^ 2 := pow_pos h.1 2
  have hlt := (sq_lt_sq₀ h.1.le (by norm_num : (0:ℝ) ≤ 2)).2 h.2
  have hr : (1:ℝ)/4 ≤ 1 / ‖z‖^2 := (div_le_div_iff₀ (by norm_num) hp).2 (by nlinarith)
  have hh : height z ^ 2 = 1 / ‖z‖^2 - 1/4 := Real.sq_sqrt (sub_nonneg.mpr hr)
  have hc : ‖z‖ ^ 2 * ((1/2 : ℝ)^2 + (σ * height z)^2) = 1 := by
    rw [mul_pow, hσ, one_mul, hh]
    field_simp [h.1.ne']; ring
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, branch, Complex.normSq_mul, Complex.normSq_eq_norm_sq z, Complex.normSq_mk]
  nlinarith only [hc]

theorem branch_intersection {σ : ℝ} (hσ : σ ^ 2 = 1) {z : ℂ} (h : Regular z) :
    ‖branch σ z‖ = 1 ∧ ‖z - branch σ z‖ = 1 := by
  refine ⟨norm_branch hσ h, ?_⟩
  rw [sub_branch]; exact norm_branch (by simpa using hσ : (-σ)^2 = 1) h

/-- After division by the centre the two solutions have real part `1/2`, and their
imaginary parts have the specified common square. -/
private theorem ratio_coords {v w : ℂ} (hv : ‖v‖ = 1) (hw : w ≠ 0) (hd : ‖w-v‖ = 1) :
    (v/w).re = 1/2 ∧ (v/w).im ^ 2 = 1 / ‖w‖^2 - 1/4 := by
  have hq : ‖v/w‖ = 1 / ‖w‖ := by rw [norm_div, hv]
  have hq' : ‖1 - v/w‖ = 1 / ‖w‖ := by
    calc ‖1 - v/w‖ = ‖(w-v)/w‖ := by rw [sub_div, div_self hw]
         _ = _ := by rw [norm_div, hd]
  have hh : Complex.normSq (1 - v/w) = Complex.normSq (v/w) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hq, hq']
  rw [Complex.normSq_sub] at hh
  simp only [Complex.normSq_one, one_mul, Complex.conj_re] at hh
  have hre : (v/w).re = 1/2 := by linarith
  refine ⟨hre, ?_⟩
  have hi := Complex.sq_norm_sub_sq_re (v/w)
  rw [hq, hre, div_pow, one_pow] at hi
  linarith

/-- The nonzero determinant rules out the two singular radii `0` and `2`. -/
theorem regular_of_transverse (v : Circle) (w : ℂ) (hd : ‖w - (v:ℂ)‖ = 1)
    (ht : (w * conj (v:ℂ)).im ≠ 0) : Regular w := by
  have hw : w ≠ 0 := fun h => ht (by simp [h])
  have hp := norm_pos_iff.mpr hw
  have hq := (ratio_coords v.norm_coe hw hd).2
  have hi : ((v:ℂ)/w).im ≠ 0 := by
    intro hi
    rw [Complex.div_im, ← sub_div] at hi
    have hz := (div_eq_zero_iff.mp hi).resolve_right (Complex.normSq_pos.mpr hw).ne'
    apply ht
    simp only [Complex.mul_im, Complex.conj_im, Complex.conj_re]
    linarith
  have hlt : (1:ℝ)/4 < 1/‖w‖^2 := by linarith [sq_pos_of_ne_zero hi]
  have hnr := (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 4) (pow_pos hp 2)).mp hlt
  exact ⟨hp, (sq_lt_sq₀ hp.le (by norm_num)).mp (by nlinarith)⟩

private def sheetSign (v : Circle) (w : ℂ) : ℝ := if 0 ≤ ((v:ℂ)/w).im then 1 else -1

private theorem sheetSign_sq (v : Circle) (w : ℂ) : sheetSign v w ^ 2 = 1 := by
  unfold sheetSign; split_ifs <;> norm_num

private theorem branch_at_base (v : Circle) {w : ℂ} (hw : w ≠ 0) (hd : ‖w - (v:ℂ)‖ = 1) :
    branch (sheetSign v w) w = v := by
  obtain ⟨hr, hi⟩ := ratio_coords v.norm_coe hw hd
  have habs : height w = |((v:ℂ)/w).im| := by rw [height, ← hi, Real.sqrt_sq_eq_abs]
  have hc : Complex.mk (1/2) (sheetSign v w * height w) = (v:ℂ)/w := by
    apply Complex.ext
    · exact hr.symm
    · change sheetSign v w * height w = _
      rw [habs, sheetSign]; split_ifs with hs
      · rw [abs_of_nonneg hs, one_mul]
      · rw [abs_of_neg (lt_of_not_ge hs)]; ring
  rw [branch, hc, mul_comm, div_mul_cancel₀ _ hw]

private theorem continuousAt_branch (σ : ℝ) {w : ℂ} (hw : w ≠ 0) : ContinuousAt (branch σ) w := by
  unfold branch height
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop (disch := positivity)

/-- A total section indexed by displacement. Outside the regular annulus we just return `v`. -/
def circleLift (v : Circle) (w e : ℂ) : Circle := by
  classical
  exact if h : Regular (w+e) then
    ⟨branch (sheetSign v w) (w+e), mem_sphere_zero_iff_norm.mpr (norm_branch (sheetSign_sq v w) h)⟩
  else v

private theorem coe_circleLift_of_regular (v : Circle) (w e : ℂ) (h : Regular (w+e)) :
    (circleLift v w e : ℂ) = branch (sheetSign v w) (w+e) := by simp [circleLift,h]

private theorem isOpen_displacements (w : ℂ) : IsOpen {e : ℂ | Regular (w+e)} :=
  isOpen_regular.preimage (continuous_const.add continuous_id)

/-- The global fallback does not lose Borel measurability. `borel Circle` is explicit
so this API does not impose a new global measurable-space instance. -/
theorem measurable_circleLift (v : Circle) (w : ℂ) :
    @Measurable ℂ Circle _ (borel Circle) (circleLift v w) := by
  classical
  have hb : Measurable (fun e : ℂ => branch (sheetSign v w) (w+e)) := by
    unfold branch height; simp only [Complex.mk_eq_add_mul_I]; fun_prop
  have hf : Measurable (fun e => (circleLift v w e : ℂ)) := by
    have heq : (fun e => (circleLift v w e : ℂ)) =
        fun e => if Regular (w+e) then branch (sheetSign v w) (w+e) else (v:ℂ) := by
      funext e; by_cases h : Regular (w+e) <;> simp [circleLift,h]
    rw [heq]
    exact Measurable.ite (isOpen_displacements w).measurableSet hb measurable_const
  have hbor : borel Circle = MeasurableSpace.comap ((↑) : Circle → ℂ) (borel ℂ) :=
    @borel_comap Circle ℂ ((↑) : Circle → ℂ) inferInstance
  rw [measurable_iff_comap_le, hbor]
  exact (MeasurableSpace.comap_comp (f := ((↑) : Circle → ℂ)) (g := circleLift v w)
    (m := borel ℂ)).le.trans (measurable_iff_comap_le.mp hf)

/-- Local section through the chosen unit point. One neighborhood works for the
edge equation and for **both** strict radial inequalities. -/
theorem circleLift_spec (v : Circle) (w : ℂ) (hd : ‖w - (v:ℂ)‖ = 1)
    (ht : (w * conj (v:ℂ)).im ≠ 0) :
    circleLift v w 0 = v ∧ ContinuousAt (circleLift v w) 0 ∧
    ∀ᶠ e in 𝓝 (0 : ℂ), ‖w + e - (circleLift v w e : ℂ)‖ = 1 ∧ 0 < ‖w+e‖ ∧ ‖w+e‖ < 2 := by
  have hreg := regular_of_transverse v w hd ht
  have hw := norm_pos_iff.mp hreg.1
  have hz : Regular (w+0) := by simpa using hreg
  have hev : ∀ᶠ e in 𝓝 (0:ℂ), Regular (w+e) := (isOpen_displacements w).mem_nhds hz
  refine ⟨Circle.ext ?_, ?_, ?_⟩
  · rw [coe_circleLift_of_regular _ _ _ hz, add_zero, branch_at_base v hw hd]
  · have hc : ContinuousAt (branch (sheetSign v w)) (w+0) := by simpa using continuousAt_branch (sheetSign v w) hw
    have hc' := hc.comp (continuous_const.add continuous_id).continuousAt
    apply (IsInducing.subtypeVal (t := Metric.sphere (0:ℂ) 1)).continuousAt_iff.mpr
    exact hc'.congr_of_eventuallyEq (hev.mono fun e he => coe_circleLift_of_regular v w e he)
  · filter_upwards [hev] with e he
    rw [coe_circleLift_of_regular _ _ _ he]
    exact ⟨(branch_intersection (sheetSign_sq v w) he).2, he⟩

/-- Existential interface, independent of the implementation. -/
theorem exists_circle_lift (v : Circle) (w : ℂ) (hd : ‖w - (v:ℂ)‖ = 1)
    (ht : (w * conj (v:ℂ)).im ≠ 0) :
    ∃ s : ℂ → Circle, s 0 = v ∧ ContinuousAt s 0 ∧
      ∀ᶠ e in 𝓝 (0 : ℂ), ‖w + e - (s e : ℂ)‖ = 1 ∧ 0 < ‖w+e‖ ∧ ‖w+e‖ < 2 :=
  ⟨circleLift v w, circleLift_spec v w hd ht⟩

/-- Two unit points a unit chord apart differ by exactly one of the two 60-degree rotations. -/
theorem div_eq_rot60_or_neg {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖w-v‖ = 1) :
    w/v = (Circle.exp (Real.pi/3) : ℂ) ∨ w/v = (Circle.exp (-(Real.pi/3)) : ℂ) := by
  have hv' : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  obtain ⟨hr,hi⟩ := ratio_coords hw hv' (by rwa [norm_sub_rev])
  rw [hv] at hi
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have him : (w/v).im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with h|h
  · left; apply Complex.ext
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three, hr]
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three, h]
  · right; apply Complex.ext
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_three, hr]
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_three, h]

#print axioms circleLift_spec
#print axioms exists_circle_lift
#print axioms measurable_circleLift
#print axioms div_eq_rot60_or_neg

end R5Geometry
