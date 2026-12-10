import Submission.Basic

/-! Uniform stability for the elementary integer transfer.  All matrix estimates
use continuous-linear-map operator norms on the sup-norm coordinate spaces. -/

open scoped BigOperators
open Matrix

namespace Erdos1Disproof

noncomputable def transferCLM {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) : (I → ℝ) →L[ℝ] (I → ℝ) :=
  (Matrix.toLin' A).toContinuousLinearMap

@[simp] theorem transferCLM_apply {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (x : I → ℝ) : transferCLM A x = A *ᵥ x := rfl

noncomputable def transferRowCLM {I : Type*} [Fintype I]
    (g : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ g).toContinuousLinearMap

@[simp] theorem transferRowCLM_apply {I : Type*} [Fintype I]
    (g x : I → ℝ) : transferRowCLM g x = g ⬝ᵥ x := rfl

/-- A fixed affine perturbation of a strictly admissible graph eventually has
positive normal coordinates and excludes the entire enlarged coefficient box. -/
theorem affine_transfer_stability {I : Type*} [Fintype I] [DecidableEq I]
    (H E : Matrix I I ℝ) (hH : H.det ≠ 0) (g : I → ℝ)
    (theta rho c₀ : ℝ) (htheta : 0 < theta) (htheta1 : theta < 1)
    (hrho : 1 < rho)
    (hgap : ∀ w : I → ℤ, w ≠ 0 →
      rho ≤ max ‖H *ᵥ (fun i => (w i : ℝ))‖
        |(fun _ : I => theta) ⬝ᵥ (H *ᵥ (fun i => (w i : ℝ)))|) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ Q : ℝ, T < Q →
      (∀ a : I → ℝ,
        (Q • H + E).transpose *ᵥ a =
          Q • (H.transpose *ᵥ (fun _ => theta)) + g →
        ∀ i, 0 < a i ∧ a i < 1) ∧
      (∀ w : I → ℤ, w ≠ 0 →
        Q + c₀ < max ‖(Q • H + E) *ᵥ (fun i => (w i : ℝ))‖
          |(Q • (H.transpose *ᵥ (fun _ => theta)) + g) ⬝ᵥ
            (fun i => (w i : ℝ))|) := by
  let F := H⁻¹
  have hFH : F * H = 1 := Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hH)
  have hHF : H * F = 1 := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH)
  have hFT : F.transpose * H.transpose = 1 := by
    rw [← Matrix.transpose_mul, hHF, Matrix.transpose_one]
  let alpha : I → ℝ := fun _ => theta
  let A := F.transpose * E.transpose
  let B := F.transpose *ᵥ g - A *ᵥ alpha
  let beta := ‖B‖
  let gamma := ‖transferCLM A‖
  let tau := min theta (1 - theta)
  let C := (‖transferCLM E‖ + ‖transferRowCLM g‖) * ‖transferCLM F‖
  have htau : 0 < tau := lt_min htheta (sub_pos.mpr htheta1)
  have hC : 0 ≤ C := mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg _)
  have hgamma : 0 ≤ gamma := norm_nonneg _
  let T := max 0 (max (2 * gamma) (max (2 * beta / tau)
    (max C ((c₀ + rho * C) / (rho - 1)))))
  refine ⟨T, le_max_left _ _, ?_⟩
  intro Q hQ
  have hQ0 : 0 < Q := lt_of_le_of_lt (le_max_left _ _) hQ
  have hQall : max (2 * gamma) (max (2 * beta / tau)
      (max C ((c₀ + rho * C) / (rho - 1)))) < Q :=
    lt_of_le_of_lt (le_max_right _ _) hQ
  have hQg : 2 * gamma < Q := lt_of_le_of_lt (le_max_left _ _) hQall
  have hQrest : max (2 * beta / tau) (max C ((c₀ + rho * C) / (rho - 1))) < Q :=
    lt_of_le_of_lt (le_max_right _ _) hQall
  have hQb : 2 * beta / tau < Q := lt_of_le_of_lt (le_max_left _ _) hQrest
  have hQlast : max C ((c₀ + rho * C) / (rho - 1)) < Q :=
    lt_of_le_of_lt (le_max_right _ _) hQrest
  have hQC : C < Q := lt_of_le_of_lt (le_max_left _ _) hQlast
  have hQr : (c₀ + rho * C) / (rho - 1) < Q :=
    lt_of_le_of_lt (le_max_right _ _) hQlast
  have hscale : Q + c₀ < (Q - C) * rho := by
    have hh := (div_lt_iff₀ (sub_pos.mpr hrho)).mp hQr
    nlinarith
  constructor
  · intro a ha i
    have ha' : Q • (H.transpose *ᵥ a) + E.transpose *ᵥ a =
        Q • (H.transpose *ᵥ alpha) + g := by
      simpa only [Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.add_mulVec, Matrix.smul_mulVec] using ha
    have he := congrArg (fun x => F.transpose *ᵥ x) ha'
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      hFT, Matrix.one_mulVec] at he
    change Q • a + A *ᵥ a = Q • alpha + F.transpose *ᵥ g at he
    let delta := a - alpha
    have hdelta : Q • delta = B - A *ᵥ delta := by
      dsimp [delta, B]
      rw [Matrix.mulVec_sub]
      ext j
      have hj := congrFun he j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linarith
    have hbound : Q * ‖delta‖ ≤ beta + gamma * ‖delta‖ := by
      calc
        _ = ‖Q • delta‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hQ0]
        _ = ‖B - A *ᵥ delta‖ := congrArg norm hdelta
        _ ≤ ‖B‖ + ‖A *ᵥ delta‖ := norm_sub_le _ _
        _ ≤ beta + gamma * ‖delta‖ :=
          add_le_add le_rfl ((transferCLM A).le_opNorm delta)
    have hsmall : ‖delta‖ < tau := by
      have hb := error_bound_of_inverse_equation (norm_nonneg delta) hgamma hQg hbound
      have hbt : 2 * beta / Q < tau := by
        apply (div_lt_iff₀ hQ0).mpr
        have := (div_lt_iff₀ htau).mp hQb
        nlinarith
      exact lt_of_le_of_lt hb hbt
    have hi : |a i - theta| < tau := by
      have hi := norm_le_pi_norm delta i
      simpa only [delta, alpha, Pi.sub_apply, Real.norm_eq_abs] using
        lt_of_le_of_lt hi hsmall
    have hi' := abs_lt.mp hi
    have ht1 : tau ≤ theta := min_le_left _ _
    have ht2 : tau ≤ 1 - theta := min_le_right _ _
    constructor <;> linarith
  · intro w hw
    let v := H *ᵥ (fun i => (w i : ℝ))
    have hFw : F *ᵥ v = (fun i => (w i : ℝ)) := by
      rw [Matrix.mulVec_mulVec, hFH, Matrix.one_mulVec]
    have hwb : ‖(fun i => (w i : ℝ))‖ ≤ ‖transferCLM F‖ * ‖v‖ := by
      rw [← hFw]
      exact (transferCLM F).le_opNorm v
    have he : ‖E *ᵥ (fun i => (w i : ℝ))‖ ≤ C * ‖v‖ := by
      have hb := (transferCLM E).le_opNorm (fun i => (w i : ℝ))
      have hm := mul_le_mul_of_nonneg_left hwb (norm_nonneg (transferCLM E))
      have hn := mul_nonneg (norm_nonneg (transferRowCLM g))
        (mul_nonneg (norm_nonneg (transferCLM F)) (norm_nonneg v))
      dsimp [C]
      dsimp only [transferCLM_apply] at hb
      nlinarith
    have hf : |g ⬝ᵥ (fun i => (w i : ℝ))| ≤ C * ‖v‖ := by
      have hb := (transferRowCLM g).le_opNorm (fun i => (w i : ℝ))
      have hm := mul_le_mul_of_nonneg_left hwb (norm_nonneg (transferRowCLM g))
      have hn := mul_nonneg (norm_nonneg (transferCLM E))
        (mul_nonneg (norm_nonneg (transferCLM F)) (norm_nonneg v))
      simp only [transferRowCLM_apply, Real.norm_eq_abs] at hb
      dsimp [C]
      nlinarith
    have hl := slab_perturbation_lower_bound v (E *ᵥ (fun i => (w i : ℝ)))
      (alpha ⬝ᵥ v) (g ⬝ᵥ (fun i => (w i : ℝ))) Q C (le_of_lt hQ0) hC he hf
    have hm := mul_le_mul_of_nonneg_left (hgap w hw) (le_of_lt (sub_pos.mpr hQC))
    have hout : Q + c₀ < max ‖Q • v + E *ᵥ (fun i => (w i : ℝ))‖
        |Q * (alpha ⬝ᵥ v) + g ⬝ᵥ (fun i => (w i : ℝ))| :=
      lt_of_lt_of_le hscale (hm.trans hl)
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, add_dotProduct,
      smul_dotProduct, smul_eq_mul, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec] using hout

end Erdos1Disproof
