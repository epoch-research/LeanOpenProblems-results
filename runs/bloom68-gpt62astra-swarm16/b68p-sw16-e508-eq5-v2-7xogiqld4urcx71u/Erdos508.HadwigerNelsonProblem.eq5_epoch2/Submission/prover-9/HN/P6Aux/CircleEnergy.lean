import Submission.HN.P6Aux.KernelScaling
import Submission.HN.P6Aux.ProfileProducts

/-! The energy identity for circular averaging on rescaled planar disks. -/
noncomputable section
open Set MeasureTheory Measure Filter Topology Metric HNProfile
open scoped ENNReal MeasureTheory Topology
namespace HNCircleKernel

/-- A bounded Borel test supported in a fixed disk. -/
structure DiskTest (R : ℝ) (a : ℂ → ℝ) : Prop where
  meas : Measurable a
  bdd : ∀ x, ‖a x‖ ≤ 1
  vanishes : ∀ x, R < ‖x‖ → a x = 0

@[simp] lemma norm_cis (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def circ (ε : ℝ) (a : ℂ → ℝ) (q : ℂ) : ℝ :=
  ε⁻¹ * ∫ t, a ((q - cis t)/(ε : ℂ)) ∂m

private lemma simple_comp (a : ℂ → ℝ) (s:ℂ) (ε:ℝ) :
    (∫ q : ℂ, a ((q-s)/(ε:ℂ))) = ε^2 * ∫ x, a x := by
  rw [integral_sub_right_eq_self (fun q:ℂ ↦ a (q/(ε:ℂ))) s]
  simpa [Complex.real_smul, div_eq_mul_inv, mul_comm, Complex.finrank_real_complex,
    abs_of_nonneg (sq_nonneg ε)] using volume.integral_comp_inv_smul a ε

private lemma swapInt {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {A : ℂ → Y → ℝ} (hM : Measurable (Function.uncurry A)) (hb : ∀ x y, ‖A x y‖ ≤ 1)
    {R : ℝ} (hs : ∀ x y, R < ‖x‖ → A x y = 0) :
    (∫ x, ∫ y, A x y ∂ν) = ∫ y, (∫ x : ℂ, A x y) ∂ν := by
  apply integral_integral_swap
  have h1 : Integrable ((closedBall (0:ℂ) R).indicator (fun _ : ℂ ↦ (1:ℝ))) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  refine (h1.comp_fst ν).mono' hM.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  by_cases hx : p.1 ∈ closedBall (0 : ℂ) R
  · simpa [hx, Function.uncurry] using hb p.1 p.2
  · simp [Function.uncurry, hs p.1 p.2 (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)), hx]

private lemma integral_pair_shift (a b : ℂ → ℝ) (ε:ℝ) (s t:ℂ) :
    (∫ q:ℂ, a ((q-s)/(ε:ℂ)) * b ((q-t)/(ε:ℂ))) =
      ε^2 * ∫ z:ℂ, a z * b (z+(s-t)/(ε:ℂ)) := by
  rw [← simple_comp (fun z ↦ a z * b (z+(s-t)/(ε:ℂ))) s ε]
  apply integral_congr_ae; apply ae_of_all; intro x; dsimp
  congr 2; ring

private lemma integral_shift_kernel (a : ℂ → ℝ) {ε:ℝ} (he : ε ≠ 0) (z:ℂ) :
    (∫ d:ℂ, κ d * a (z+d/(ε:ℂ))) =
      ε^2 * ∫ w:ℂ, κ ((ε:ℂ)*(w-z)) * a w := by
  have h := simple_comp (fun w ↦ κ ((ε:ℂ)*(w-z)) * a w) (-(ε:ℂ)*z) ε
  refine Eq.trans ?_ h
  apply integral_congr_ae; apply ae_of_all; intro d; dsimp
  have hn : (ε:ℂ) ≠ 0 := by exact_mod_cast he
  congr 2 <;> field_simp <;> ring

lemma norm_outside {ε R : ℝ} (he : 0 < ε) {q : ℂ}
    (h : ε*R+1 < ‖q‖) (t : ℝ) : R < ‖(q-cis t)/(ε:ℂ)‖ := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he]
  apply (lt_div_iff₀ he).mpr
  have g := norm_add_le (q - cis t) (cis t)
  rw [sub_add_cancel, norm_cis] at g; linarith

/-- Exact unnormalized bilinear energy. The Jacobian for the physical output is incorporated
by `dq / ε` (the left side), without introducing implicit branches of a perturbed Radon map. -/
theorem circ_energy {R ε : ℝ} (he : 0 < ε) {a b : ℂ → ℝ} (ha : DiskTest R a) (hb : DiskTest R b) :
    (∫ q, circ ε a q * circ ε b q) / ε = ∫ p : ℂ × ℂ, (a p.1 * b p.2) *
      (ε * κ ((ε : ℂ) * (p.2-p.1))) ∂(disk R).prod (disk R) := by
  have ham := ha.meas
  have hbm := hb.meas
  let J (q : ℂ) (st : ℝ × ℝ) := a ((q-cis st.1)/(ε:ℂ)) * b ((q-cis st.2)/(ε:ℂ))
  let K (z : ℂ) (st : ℝ × ℝ) := a z * b (z+(cis st.1-cis st.2)/(ε:ℂ))
  have swap1 : (∫ q, ∫ st, J q st ∂m.prod m) = ∫ st, (∫ q, J q st) ∂m.prod m := by
    apply swapInt (R := ε*R+1)
    · dsimp [J,Function.uncurry]; fun_prop (disch := assumption)
    · intro q st; simp only [J, norm_mul]; exact mul_le_one₀ (ha.bdd _) (norm_nonneg _) (hb.bdd _)
    · intro q st hq; simp [J, ha.vanishes _ (norm_outside he hq _)]
  have swap2 : (∫ z, ∫ st, K z st ∂m.prod m) = ∫ st, (∫ z, K z st) ∂m.prod m := by
    apply swapInt (R := R)
    · dsimp [K, Function.uncurry]; fun_prop (disch := assumption)
    · intro z st; simp only [K, norm_mul]; exact mul_le_one₀ (ha.bdd _) (norm_nonneg _) (hb.bdd _)
    · intro z st hz; simp [K, ha.vanishes _ hz]
  have hshift (st:ℝ × ℝ) : (∫ q, J q st) = ε^2 * ∫ z, K z st :=
    integral_pair_shift a b ε (cis st.1) (cis st.2)
  have hj (x:ℂ) : circ ε a x * circ ε b x = ε⁻¹ ^ 2 * ∫ st, J x st ∂m.prod m := by
    rw [integral_prod_mul (fun t ↦ a ((x-cis t)/(ε:ℂ))) (fun t ↦ b ((x-cis t)/(ε:ℂ)))]
    unfold circ; ring
  have hker (z : ℂ) : (∫ st, K z st ∂m.prod m) =
      ε^2 * ∫ w, a z * b w * κ ((ε:ℂ)*(w-z)) := by
    simp only [K, integral_const_mul]
    rw [integral_cis_sub (f := fun d ↦ b (z+d/(ε:ℂ))) (show AEStronglyMeasurable _ _ from (hbm.comp (by fun_prop)).aestronglyMeasurable)]
    simp only [smul_eq_mul]
    rw [integral_shift_kernel _ he.ne']
    rw [show (fun w : ℂ ↦ a z * b w * κ ((ε : ℂ) * (w - z))) = (fun w ↦ a z * (κ ((ε : ℂ) * (w-z)) * b w)) by funext w; ring, integral_const_mul]
    ring
  simp only [hj, integral_const_mul, swap1, hshift, ← swap2, hker]
  have sub (z : ℂ) : (∫ w, a z * b w * κ ((ε:ℂ)*(w-z))) =
      ∫ w, a z * b w * κ ((ε:ℂ)*(w-z)) ∂disk R := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    rw [mem_closedBall_zero_iff, not_le] at hw
    simp [hb.vanishes _ hw]
  have abint : Integrable (fun p : ℂ × ℂ ↦ (a p.1 * b p.2) * (ε * κ ((ε:ℂ)*(p.2-p.1))))
      ((disk R).prod (disk R)) := by
    apply (integrable_scaled_κ_sub R ε).bdd_mul
    · fun_prop (disch := assumption)
    · refine .of_forall (fun p ↦ ?_)
      rw [norm_mul]; exact mul_le_one₀ (ha.bdd _) (norm_nonneg _) (hb.bdd _)
  rw [integral_prod _ abint]
  simp only [show ∀ z w, a z * b w * (ε * κ ((ε:ℂ)*(w-z))) = ε * (a z * b w * κ ((ε:ℂ)*(w-z))) by intros; ring,
    integral_const_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0:ℂ) R)
    (f := fun z ↦ ∫ w, a z * b w * κ ((ε:ℂ)*(w-z))) (by
      intro z hz
      rw [mem_closedBall_zero_iff, not_le] at hz; simp [ha.vanishes _ hz])]
  simp_rw [sub]
  unfold disk; field_simp

end HNCircleKernel
