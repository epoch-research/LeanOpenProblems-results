import Submission.HNWork.GaussianDual
import Submission.HNWork.Spectral

/-! # Physical characters and the scaled projections of the algebraic plane -/

noncomputable section
open Function Set Filter MeasureTheory Topology Complex
open scoped ComplexConjugate

namespace HNWork.Micro
open HNWork.Stationary HNWork.Dual HNWork.GaussianTower

abbrev YΩ := X Ω

/-- Continuity refers to the given complex embedding of the *sites*, not to a
hypothetical discrete topology on the sites used to construct `Dual.X`. -/
def Phys : Set YΩ := {x | Continuous x.val}

theorem mem_Phys_iff_continuousAt (x : YΩ) : x ∈ Phys ↔ ContinuousAt x.val 0 :=
  ⟨fun h ↦ (h : Continuous x.val).continuousAt, continuous_of_continuousAt_zero (hom x)⟩

theorem measurableSet_Phys : MeasurableSet Phys := by
  have he : Phys = {x : YΩ | ∀ k : ℕ, ∃ m : ℕ, ∀ a : Ω,
      a ∈ Metric.ball 0 (1/((m:ℝ)+1)) → x.val a ∈ Metric.ball 0 (1/((k:ℝ)+1))} := by
    ext x
    rw [mem_Phys_iff_continuousAt]
    change Tendsto x.val (𝓝 0) (𝓝 (x.val 0)) ↔ _
    rw [x.property.1, Metric.nhds_basis_ball_inv_nat_succ.tendsto_iff
      Metric.nhds_basis_ball_inv_nat_succ]
    simp
  rw [he]
  simp only [ofPred_forall, ofPred_exists]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun a ↦
    MeasurableSet.iInter fun _ ↦ (continuous_eval a).measurable Metric.isOpen_ball.measurableSet

local notation "A" => algebraicClosure ℚ ℂ

-- The exact chord calculation is from `hnlab/regular/Kernel.lean`.
lemma algClosure_sq_root {x : ℂ} (h : x ^ 2 ∈ A) : x ∈ A := by
  rw [mem_algebraicClosure_iff'] at h ⊢
  exact IsIntegral.of_pow (by decide : 0 < 2) h

lemma algClosure_I : I ∈ A := by
  apply algClosure_sq_root
  rw [Complex.I_sq]
  exact (A).neg_mem (A).one_mem

lemma algClosure_conj {x : ℂ} (hx : x ∈ A) : conj x ∈ A := by
  exact (map_mem_algebraicClosure_iff (Complex.conjAe.restrictScalars ℚ).toAlgHom).mpr hx

/-- Every small algebraic translation is a genuine difference of algebraic unit directions. -/
theorem alg_small_exact_chord {z : ℂ} (hz : z ∈ A) (hbound : ‖z‖ ≤ 2) :
    ∃ a b : ℂ, a ∈ A ∧ b ∈ A ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ a - b = z := by
  by_cases h0 : z = 0
  · exact ⟨1, 1, (A).one_mem, (A).one_mem, norm_one, norm_one, by simp [h0]⟩
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr h0
  have hrA : (r : ℂ) ∈ A := by
    apply algClosure_sq_root
    have he : (r : ℂ) ^ 2 = conj z * z := by
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm]
      push_cast
      rfl
    rw [he]
    exact (A).mul_mem (algClosure_conj hz) hz
  let s := Real.sqrt (1 - r ^ 2 / 4)
  have hs : s ^ 2 = 1 - r ^ 2 / 4 := by
    apply Real.sq_sqrt
    change r ≤ 2 at hbound
    nlinarith [mul_nonneg (show 0 ≤ 2-r by linarith) (show 0 ≤ 2+r by linarith)]
  have hsA : (s : ℂ) ∈ A := by
    apply algClosure_sq_root
    rw [← Complex.ofReal_pow, hs]
    push_cast
    exact (A).sub_mem (A).one_mem ((A).div_mem ((A).pow_mem hrA 2) ((A).natCast_mem 4))
  let t := z / (r : ℂ)
  have ht : t ∈ A := (A).div_mem hz hrA
  have htn : ‖t‖ = 1 := by
    dsimp [t]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact div_self hr.ne'
  let p : ℂ := (r / 2 : ℝ) + (s : ℂ) * I
  let q : ℂ := (-r / 2 : ℝ) + (s : ℂ) * I
  have hp : p ∈ A := by
    dsimp [p]; push_cast
    exact (A).add_mem ((A).div_mem hrA ((A).natCast_mem 2)) ((A).mul_mem hsA algClosure_I)
  have hq : q ∈ A := by
    dsimp [q]; push_cast
    exact (A).add_mem ((A).div_mem ((A).neg_mem hrA) ((A).natCast_mem 2)) ((A).mul_mem hsA algClosure_I)
  have hpn : ‖p‖ = 1 := by
    have h := Complex.normSq_add_mul_I (r/2) s
    change Complex.normSq p = _ at h
    rw [← Complex.sq_norm] at h
    nlinarith [norm_nonneg p]
  have hqn : ‖q‖ = 1 := by
    have h := Complex.normSq_add_mul_I (-r/2) s
    change Complex.normSq q = _ at h
    rw [← Complex.sq_norm] at h
    nlinarith [norm_nonneg q]
  refine ⟨t*p, t*q, (A).mul_mem ht hp, (A).mul_mem ht hq, by simp [htn, hpn],
    by simp [htn, hqn], ?_⟩
  rw [← mul_sub]
  have hdiff : p - q = (r : ℂ) := by dsimp [p,q]; push_cast; ring
  rw [hdiff]
  exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hr.ne')

theorem exists_unit_chord (t : Ω) (ht : ‖t‖ ≤ 2) : ∃ u v : U, (u : Ω) - v = t := by
  obtain ⟨a,b,ha,hb,han,hbn,hab⟩ := alg_small_exact_chord t.2 ht
  exact ⟨⟨⟨a,ha⟩, mem_sphere_zero_iff_norm.mpr han⟩,
    ⟨⟨b,hb⟩, mem_sphere_zero_iff_norm.mpr hbn⟩, Subtype.ext hab⟩

/-- Inclusion in the specified copy of the algebraic numbers. -/
def asΩ : B →+* Ω := Subring.inclusion ((B_le_iff (A).toSubfield.toSubring).mpr
  ⟨algClosure_I, (A).inv_mem ((A).natCast_mem 65)⟩)

@[simp] theorem coe_asΩ (z : B) : (asΩ z : ℂ) = z.val := rfl

theorem asΩ_injective : Injective asΩ := fun _ _ h ↦ Subtype.ext (congrArg (fun a : Ω ↦ (a : ℂ)) h)

/-- Scaling on the full dual, before restriction to the Gaussian tower. -/
def scale (t : Ω) : YΩ →+ YΩ := precomp (AddMonoidHom.mulLeft t)

theorem scale_mem_Phys_iff {t : Ω} (ht : t ≠ 0) (x : YΩ) : scale t x ∈ Phys ↔ x ∈ Phys := by
  constructor
  · intro h
    have hc := (show Continuous (fun a : Ω ↦ x.val (t*a)) from h).comp
      (continuous_const_mul t⁻¹)
    change Continuous x.val
    simpa [Function.comp_def, ← mul_assoc, ht] using hc
  · exact fun h ↦ (show Continuous x.val from h).comp (continuous_const_mul t)

/-- Projection at an algebraic multiplier; `P 0` is allowed. -/
def P (t : Ω) : YΩ →+ X B := precomp ((AddMonoidHom.mulLeft t).comp asΩ.toAddMonoidHom)

@[simp] theorem P_apply (t : Ω) (x : YΩ) (z : B) : (P t x).val z = x.val (t * asΩ z) := rfl

@[fun_prop] theorem continuous_P (t : Ω) : Continuous (P t) := continuous_precomp _

theorem P_sub (s t : Ω) (x : YΩ) : P (s-t) x = P s x - P t x := by
  apply Subtype.ext; funext z
  change x.val ((s-t)*asΩ z) = x.val (s*asΩ z) - x.val (t*asΩ z)
  rw [sub_mul]; exact (hom x).map_sub _ _

theorem P_unit (u : U) (x : YΩ) : P (u : Ω) x = P 1 (dualRotate u x) := by
  apply Subtype.ext; funext z; simp [P_apply]

theorem P_unit_chord (t : Ω) (ht : ‖t‖ ≤ 2) :
    ∃ u v : U, ∀ x : YΩ, P t x = P 1 (dualRotate u x) - P 1 (dualRotate v x) := by
  obtain ⟨u,v,rfl⟩ := exists_unit_chord t ht
  exact ⟨u,v,fun x ↦ by rw [P_sub, P_unit, P_unit]⟩

end HNWork.Micro
