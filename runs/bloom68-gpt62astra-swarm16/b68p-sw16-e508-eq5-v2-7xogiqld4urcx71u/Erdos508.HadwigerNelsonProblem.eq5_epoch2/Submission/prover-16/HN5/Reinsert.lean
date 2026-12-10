import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Submission.HN12.AllDouble

/-!
# Reinserting a point as a sum of two unit vectors

`U y r θ` and `V y r θ` are *real* angular lifts. They are defined everywhere,
without taking `arg` of the unrotated point; in particular the base identities
hold for every real `θ`, even across the principal-argument cut. `Small y r`
is a single neighborhood of `(0, 1)` that works for all `θ`.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ContDiff

namespace HN5.Reinsert

/-- The unit vector with real angle `θ`. -/
def cis (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

@[simp] theorem norm_cis (θ : ℝ) : ‖cis θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Translate `q-x = y + r cis θ` into the frame rotating with `θ`. -/
def rotated (y : ℂ) (r θ : ℝ) : ℂ := (r : ℂ) + y * cis (-θ)

theorem cis_mul_rotated (y : ℂ) (r θ : ℝ) :
    cis θ * rotated y r θ = y + (r : ℂ) * cis θ := by
  rw [rotated, mul_add, mul_left_comm (cis θ) y, ← cis_add]
  simp [mul_comm, add_comm]

/-- Angular width for the ordered decomposition of a displacement in the disk of radius 2. -/
def opening (w : ℂ) : ℝ := Real.arccos (‖w‖ / 2)

/-- Upper angular branch, uniquely specified here as a real-valued formula. -/
def U (y : ℂ) (r θ : ℝ) : ℝ := θ + (rotated y r θ).arg + opening (rotated y r θ)

/-- Lower angular branch, with the same center angle (before adding/subtracting the opening). -/
def V (y : ℂ) (r θ : ℝ) : ℝ := θ + (rotated y r θ).arg - opening (rotated y r θ)

/-- A uniform open neighborhood in perturbation and radius, independent of the angle. -/
def Small (y : ℂ) (r : ℝ) : Prop := ‖y‖ + |r - 1| < 1

@[simp] theorem small_base : Small 0 1 := by norm_num [Small]

@[simp] theorem rotated_base (θ : ℝ) : rotated 0 1 θ = 1 := by simp [rotated]

@[simp] theorem opening_one : opening 1 = π / 3 := by
  rw [opening, norm_one, ← Real.cos_pi_div_three, Real.arccos_cos] <;> linarith [Real.pi_pos]

@[simp] theorem U_base (θ : ℝ) : U 0 1 θ = θ + π / 3 := by simp [U]

@[simp] theorem V_base (θ : ℝ) : V 0 1 θ = θ - π / 3 := by simp [V]

/-- Joint Borel measurability even outside the regular neighborhood. -/
@[fun_prop] theorem measurable_U : Measurable (fun p : (ℂ × ℝ) × ℝ ↦ U p.1.1 p.1.2 p.2) := by
  unfold U opening rotated cis
  fun_prop (disch := assumption)

@[fun_prop] theorem measurable_V : Measurable (fun p : (ℂ × ℝ) × ℝ ↦ V p.1.1 p.1.2 p.2) := by
  unfold V opening rotated cis
  fun_prop (disch := assumption)

theorem norm_rotated_sub_one_le (y : ℂ) (r θ : ℝ) :
    ‖rotated y r θ - 1‖ ≤ ‖y‖ + |r - 1| := by
  calc
    ‖rotated y r θ - 1‖ = ‖y * cis (-θ) + ((r - 1 : ℝ) : ℂ)‖ := by
      unfold rotated; push_cast; congr 1; ring
    _ ≤ ‖y * cis (-θ)‖ + ‖((r - 1 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = ‖y‖ + |r - 1| := by
      rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem Small.regular {y : ℂ} {r : ℝ} (h : Small y r) (θ : ℝ) :
    0 < (rotated y r θ).re ∧ ‖rotated y r θ‖ < 2 := by
  have hb := (norm_rotated_sub_one_le y r θ).trans_lt h
  have hre := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hb)).1
  have hn := norm_sub_norm_le (rotated y r θ) (1 : ℂ)
  simp only [Complex.sub_re, Complex.one_re] at hre
  rw [norm_one] at hn
  constructor <;> linarith

private theorem cis_add_cis_neg (t : ℝ) : cis t + cis (-t) = 2 * (Real.cos t : ℂ) := by
  rw [two_mul]
  apply Complex.ext <;>
    simp only [cis, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
      add_neg_cancel, add_zero]

/-- The formula works on the entire *closed* disk of radius 2 (including 0),
not only where the branches are smooth. -/
theorem cis_U_add_cis_V_of_norm_le {y : ℂ} {r θ : ℝ} (h : ‖rotated y r θ‖ ≤ 2) :
    cis (U y r θ) + cis (V y r θ) = y + (r : ℂ) * cis θ := by
  set w := rotated y r θ
  have hc : Real.cos (opening w) = ‖w‖ / 2 :=
    Real.cos_arccos (by linarith [norm_nonneg w]) (by linarith)
  have htwo : (2 : ℂ) * (Real.cos (opening w) : ℂ) = (‖w‖ : ℂ) := by rw [hc]; push_cast; ring
  change cis ((θ + w.arg) + opening w) + cis ((θ + w.arg) - opening w) = _
  rw [sub_eq_add_neg, cis_add (θ + w.arg), cis_add (θ + w.arg), ← mul_add,
    cis_add_cis_neg, htwo, cis_add, mul_assoc, mul_comm (cis w.arg)]
  rw [show (‖w‖ : ℂ) * cis w.arg = w from Complex.norm_mul_exp_arg_mul_I w]
  exact cis_mul_rotated y r θ

theorem Small.cis_U_add_cis_V {y : ℂ} {r : ℝ} (h : Small y r) (θ : ℝ) :
    cis (U y r θ) + cis (V y r θ) = y + (r : ℂ) * cis θ :=
  cis_U_add_cis_V_of_norm_le (h.regular θ).2.le

/-- Reinsert at an arbitrary common center. -/
theorem Small.reinsert {y : ℂ} {r : ℝ} (h : Small y r) (x : ℂ) (θ : ℝ) :
    x + cis (U y r θ) + cis (V y r θ) = x + y + (r : ℂ) * cis θ := by
  rw [add_assoc, h.cis_U_add_cis_V, add_assoc]

/-- Smoothness of the explicitly rotated frame in *all* variables. -/
@[fun_prop] theorem contDiff_rotated {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : (ℂ × ℝ) × ℝ ↦ rotated p.1.1 p.1.2 p.2) := by
  have h : ContDiff ℝ n ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  unfold rotated cis; fun_prop

private theorem contDiffAt_arg {w : ℂ} {n : ℕ∞ω} (hw : 0 < w.re) :
    ContDiffAt ℝ n Complex.arg w := by
  have hl := (Complex.contDiffAt_log (n := n) (x := w) (Or.inl hw)).restrict_scalars ℝ
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using Complex.imCLM.contDiff.contDiffAt.comp w hl

private theorem contDiffAt_opening {w : ℂ} {n : ℕ∞ω} (h₀ : 0 < w.re) (h₂ : ‖w‖ < 2) :
    ContDiffAt ℝ n opening w := by
  have hw : w ≠ 0 := Complex.slitPlane_ne_zero (Or.inl h₀)
  exact (Real.contDiffAt_arccos (by linarith [norm_nonneg w] : ‖w‖ / 2 ≠ -1)
    (by linarith : ‖w‖ / 2 ≠ 1)).comp w ((contDiffAt_norm ℝ hw).div_const 2)

/-- Real smoothness jointly in `(perturbation, radius, angle)` on the regular neighborhood. -/
theorem Small.contDiffAt_U {y : ℂ} {r : ℝ} (h : Small y r) (θ : ℝ) {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun p : (ℂ × ℝ) × ℝ ↦ U p.1.1 p.1.2 p.2) ((y, r), θ) := by
  obtain ⟨h₁, h₂⟩ := h.regular θ
  exact (contDiffAt_snd.add ((contDiffAt_arg h₁).comp ((y, r), θ) contDiff_rotated.contDiffAt)).add
    ((contDiffAt_opening h₁ h₂).comp ((y, r), θ) contDiff_rotated.contDiffAt)

theorem Small.contDiffAt_V {y : ℂ} {r : ℝ} (h : Small y r) (θ : ℝ) {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun p : (ℂ × ℝ) × ℝ ↦ V p.1.1 p.1.2 p.2) ((y, r), θ) := by
  obtain ⟨h₁, h₂⟩ := h.regular θ
  exact (contDiffAt_snd.add ((contDiffAt_arg h₁).comp ((y, r), θ) contDiff_rotated.contDiffAt)).sub
    ((contDiffAt_opening h₁ h₂).comp ((y, r), θ) contDiff_rotated.contDiffAt)

theorem Small.continuousAt_U {y : ℂ} {r : ℝ} (h : Small y r) (θ : ℝ) :
    ContinuousAt (fun p : (ℂ × ℝ) × ℝ ↦ U p.1.1 p.1.2 p.2) ((y, r), θ) :=
  (h.contDiffAt_U (n := 1) θ).continuousAt

theorem Small.continuousAt_V {y : ℂ} {r : ℝ} (h : Small y r) (θ : ℝ) :
    ContinuousAt (fun p : (ℂ × ℝ) × ℝ ↦ V p.1.1 p.1.2 p.2) ((y, r), θ) :=
  (h.contDiffAt_V (n := 1) θ).continuousAt

theorem Small.hasStrictFDerivAt_U {y : ℂ} {r : ℝ} (h : Small y r) (θ : ℝ) :
    let f := fun p : (ℂ × ℝ) × ℝ ↦ U p.1.1 p.1.2 p.2
    HasStrictFDerivAt f (fderiv ℝ f ((y, r), θ)) ((y, r), θ) :=
  (h.contDiffAt_U (n := 1) θ).hasStrictFDerivAt one_ne_zero

theorem Small.hasStrictFDerivAt_V {y : ℂ} {r : ℝ} (h : Small y r) (θ : ℝ) :
    let f := fun p : (ℂ × ℝ) × ℝ ↦ V p.1.1 p.1.2 p.2
    HasStrictFDerivAt f (fderiv ℝ f ((y, r), θ)) ((y, r), θ) :=
  (h.contDiffAt_V (n := 1) θ).hasStrictFDerivAt one_ne_zero

theorem hasStrictDerivAt_U_base (θ : ℝ) : HasStrictDerivAt (U 0 1) 1 θ := by
  simpa only [show U 0 1 = fun t ↦ t + π / 3 from funext U_base, id_eq] using
    (hasStrictDerivAt_id θ).add_const (π / 3)

theorem hasStrictDerivAt_V_base (θ : ℝ) : HasStrictDerivAt (V 0 1) 1 θ := by
  simpa only [show V 0 1 = fun t ↦ t - π / 3 from funext V_base, id_eq, sub_eq_add_neg] using
    (hasStrictDerivAt_id θ).add_const (-(π / 3))

private theorem angular_block {g : (ℂ × ℝ) × ℝ → ℝ} {θ : ℝ} {D : (ℂ × ℝ) × ℝ →L[ℝ] ℝ}
    (hg : HasStrictFDerivAt g D ((0, 1), θ))
    (hθ : HasStrictDerivAt (fun t ↦ g ((0, 1), t)) 1 θ) (t : ℝ) : D (0, t) = t := by
  have e := (hg.hasFDerivAt.comp θ (hasFDerivAt_prodMk_right (0, 1) θ)).unique
    hθ.hasDerivAt.hasFDerivAt
  simpa using DFunLike.congr_fun e t

/-- Angular block of the *joint* differential. -/
theorem fderiv_U_base_angle (θ t : ℝ) :
    fderiv ℝ (fun p : (ℂ × ℝ) × ℝ ↦ U p.1.1 p.1.2 p.2) ((0, 1), θ) (0, t) = t :=
  angular_block (small_base.hasStrictFDerivAt_U θ) (hasStrictDerivAt_U_base θ) t

theorem fderiv_V_base_angle (θ t : ℝ) :
    fderiv ℝ (fun p : (ℂ × ℝ) × ℝ ↦ V p.1.1 p.1.2 p.2) ((0, 1), θ) (0, t) = t :=
  angular_block (small_base.hasStrictFDerivAt_V θ) (hasStrictDerivAt_V_base θ) t

/-- Closeness of both real lifts is uniform in the *unrestricted* angle. -/
theorem exists_uniform_close {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {y : ℂ} {r : ℝ}, ‖y‖ + |r - 1| < δ → ∀ θ : ℝ,
      |U y r θ - (θ + π / 3)| < ε ∧ |V y r θ - (θ - π / 3)| < ε := by
  have ha := (contDiffAt_arg (n := 1) (w := 1) (by norm_num)).continuousAt
  have hb := (contDiffAt_opening (n := 1) (w := 1) (by norm_num) (by norm_num)).continuousAt
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp ((ha.add hb).prodMk (ha.sub hb)) ε hε
  refine ⟨δ, hδ, fun {y r} h θ ↦ ?_⟩
  have hdist : dist (rotated y r θ) 1 < δ := by
    rw [dist_eq_norm]; exact (norm_rotated_sub_one_le y r θ).trans_lt h
  have hw := hd hdist
  simp only [Prod.dist_eq, Real.dist_eq, Pi.add_apply, Pi.sub_apply, opening_one, Complex.arg_one,
    zero_add, zero_sub, max_lt_iff] at hw
  unfold U V
  rw [show θ + (rotated y r θ).arg + opening (rotated y r θ) - (θ + π / 3) =
      (rotated y r θ).arg + opening (rotated y r θ) - π / 3 by ring,
    show θ + (rotated y r θ).arg - opening (rotated y r θ) - (θ - π / 3) =
      (rotated y r θ).arg - opening (rotated y r θ) - -(π / 3) by ring]
  exact hw

theorem periodic_cis : Function.Periodic cis (2 * π) := by
  intro t
  simpa only [cis, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_mul_I_periodic (t : ℂ)

private theorem rotated_add_turn (y : ℂ) (r θ : ℝ) : rotated y r (θ + 2 * π) = rotated y r θ := by
  simp only [rotated, show -(θ + 2 * π) = -θ - 2 * π by ring, periodic_cis.sub_eq]

theorem U_add_turn (y : ℂ) (r θ : ℝ) : U y r (θ + 2 * π) = U y r θ + 2 * π := by
  rw [U, U, rotated_add_turn]; ring

theorem V_add_turn (y : ℂ) (r θ : ℝ) : V y r (θ + 2 * π) = V y r θ + 2 * π := by
  rw [V, V, rotated_add_turn]; ring

end HN5.Reinsert
