import Submission.PNSumTwist
import Submission.PNSumLSeries

/-! A bound for the analytic reciprocal of zeta. The factor `s-1` can be
very large at the heights in `band`. We apply the zero-free estimate at
scale `U = sqrt T` to make the logarithmic derivative small enough to
move horizontally to the right of 1. -/

set_option autoImplicit false
noncomputable section
namespace E970.PN
open Filter

/-- Comparison on a segment where the logarithmic derivative is small
relative to the inverse length. -/
private lemma compare_on_segment {s z : ℂ} {H : ℂ → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (hsize : C * ‖z - s‖ ≤ 1/2)
    (hd : ∀ w ∈ segment ℝ s z, DifferentiableAt ℂ H w)
    (hb : ∀ w ∈ segment ℝ s z, ‖deriv H w‖ ≤ C * ‖H w‖) :
    ‖H z‖ ≤ 2 * ‖H s‖ := by
  have hs := left_mem_segment ℝ s z
  have hz := right_mem_segment ℝ s z
  have hcomp : IsCompact (segment ℝ s z) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hcont : ContinuousOn (fun w ↦ ‖H w‖) (segment ℝ s z) :=
    fun w hw ↦ (hd w hw).continuousAt.norm.continuousWithinAt
  obtain ⟨v,hv,hmax⟩ := hcomp.exists_isMaxOn ⟨s,hs⟩ hcont
  have hderiv : ∀ w ∈ segment ℝ s z, ‖deriv H w‖ ≤ C * ‖H v‖ := fun w hw ↦
    (hb w hw).trans (mul_le_mul_of_nonneg_left (hmax hw) hc)
  have hhalf : ‖H v‖ - ‖H s‖ ≤ 1/2 * ‖H v‖ := calc
    _ ≤ ‖H v - H s‖ := norm_sub_norm_le _ _
    _ ≤ C * ‖H v‖ * ‖v - s‖ :=
      (convex_segment s z).norm_image_sub_le_of_norm_deriv_le hd hderiv hs hv
    _ = C * ‖v - s‖ * ‖H v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hv) hc).trans hsize) (norm_nonneg _)
  exact (hmax hz).trans (by linarith)

private lemma band_convex (T : ℝ) (k : ℕ) : Convex ℝ (band T k) := by
  intro z hz w hw a b ha hb hab
  have aux {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) : |a*u + b*v| ≤ r := calc
    _ ≤ |a*u| + |b*v| := abs_add_le _ _
    _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a*r + b*r := by gcongr
    _ = _ := by rw [← add_mul, hab, one_mul]
  simp only [band, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rw [show a * z.re + b * w.re - 1 = a * (z.re - 1) + b * (w.re - 1) by linarith]
  exact ⟨aux hz.1 hw.1, aux hz.2 hw.2⟩

/-- Find a nearby point of absolute convergence and compare the factors `s−1`.
The whole segment is in the band of the smaller scale. -/
private lemma shift_point {U : ℝ} (hU : 4 ≤ U) {k : ℕ} {s : ℂ} (hs : s ∈ band (U^2) k) :
    ∃ z : ℂ, z.re = 1 + 1/U^200 ∧ segment ℝ s z ⊆ band U (2*k) ∧
      U^150 * ‖z-s‖ ≤ 1/2 ∧ ‖s-1‖ ≤ 3 * ‖z-1‖ := by
  have hu : 0 < U := by linarith
  have hu' : 1 ≤ U := by linarith
  have hδ : 0 < 1/U^200 := by positivity
  have hδ' : 1/U^200 ≤ 1/U^100 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hu' (by decide))
  have hsr : |s.re-1| ≤ 1/U^200 := by
    simpa only [← pow_mul, show 2*100 = 200 by decide] using hs.1
  have hsi : |s.im| ≤ U^(2*k) := by rw [pow_mul]; exact hs.2
  let z := s + ((1 + 1/U^200 - s.re : ℝ):ℂ)
  have hr : z.re = 1 + 1/U^200 := by simp only [z, Complex.add_re, Complex.ofReal_re]; ring
  have hi : z.im = s.im := by simp only [z, Complex.add_im, Complex.ofReal_im, add_zero]
  have hdist : ‖z-s‖ ≤ 2 * (1/U^200) := by
    rw [show z-s = ((1 + 1/U^200 - s.re : ℝ):ℂ) from add_sub_cancel_left _ _,
      Complex.norm_real, Real.norm_eq_abs]
    rw [abs_le] at hsr ⊢
    constructor <;> linarith
  refine ⟨z, hr, (band_convex _ _).segment_subset ⟨hsr.trans hδ', hsi⟩ ?_, ?_, ?_⟩
  · refine ⟨?_, by rw [hi]; exact hsi⟩
    rw [hr, add_sub_cancel_left, abs_of_pos hδ]
    exact hδ'
  · calc
      _ ≤ U^150 * (2 * (1/U^200)) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = (2 * U^150) / U^200 := by ring
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)]
        have hle := pow_le_pow_right₀ hu' (by decide : 150 + 1 ≤ 200)
        rw [pow_succ] at hle
        linarith only [hle, mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ U^150)]
  · have hh := Complex.re_le_norm (z-1)
    rw [Complex.sub_re, Complex.one_re, hr] at hh
    have hdiff := norm_sub_norm_le (s-1) (z-1)
    rw [sub_sub_sub_cancel_right, norm_sub_rev s z] at hdiff
    linarith only [hh, hdiff, hdist]

private lemma zeta_right_bound (hr : RegBound) : ∀ᶠ U : ℝ in atTop,
    ∀ z : ℂ, z.re = 1 + 1/U^200 → ‖(riemannZeta z)⁻¹‖ ≤ 2 * U^200 := by
  filter_upwards [regular_zeta hr 1, eventually_ge_atTop (4:ℝ)] with U h hU
  intro z hz
  have hu : 0 < U := by linarith
  have hu' : 1 ≤ U := by linarith
  let r := 1 + 1/U^200
  have hr' : 1 < r := lt_add_of_pos_right 1 (by positivity)
  have hr₀ : 0 < r := by linarith
  have hr₁ : (r:ℂ) ≠ 1 := by exact_mod_cast hr'.ne'
  have hr₂ : r - 1 = 1/U^200 := add_sub_cancel_left _ _
  have hr₃ : |(r:ℂ).re - 1| ≤ 1/U := by
    rw [Complex.ofReal_re, abs_of_pos (sub_pos.mpr hr'), hr₂]
    apply one_div_le_one_div_of_le hu
    simpa only [pow_one] using pow_le_pow_right₀ hu' (by decide : 1 ≤ 200)
  obtain ⟨G,hG,_,hb⟩ := h
  apply (inv_zeta_bound hr' hz.ge).trans
  rw [hG _ hr₀ hr₁]
  apply (norm_add_le _ _).trans
  have hGb := hb _ hr₃ (by simp [hu.le])
  have he : ‖1 / ((r:ℂ)-1)‖ = U^200 := by
    rw [norm_div, norm_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hr'.le), hr₂, one_div_one_div]
  linarith only [hGb,he,pow_le_pow_right₀ hu' (by decide : 4 ≤ 200)]

/-- Control of `(s-1)/H(s)`, uniformly in the height exponent `k`. -/
lemma zeta_reciprocal (hz : ZeroBound) (hr : RegBound) (k : ℕ) : ∀ᶠ U : ℝ in atTop,
    ∃ H : ℂ → ℂ, (∀ z : ℂ, 1 < z.re → H z = (z-1) * riemannZeta z) ∧
      ∀ s ∈ band (U^2) k, DifferentiableAt ℂ H s ∧ H s ≠ 0 ∧ ‖(s-1) / H s‖ ≤ 12 * U^200 := by
  filter_upwards [hz (2*k), zeta_right_bound hr, eventually_ge_atTop (4:ℝ)] with U hZ hR hU
  have hu : 0 < U := by linarith
  obtain ⟨H,he,hd,hb⟩ := hZ 1 (by rw [Nat.cast_one]; exact one_le_pow₀ (by linarith)) 1
  have he' : ∀ z : ℂ, 1 < z.re → H z = (z-1) * riemannZeta z := by
    intro z hz
    simpa only [if_true, DirichletCharacter.LFunction_modOne_eq] using he z hz
  have hne : ∀ w ∈ band U (2*k), H w ≠ 0 := fun w hw ↦
    norm_pos_iff.mp ((by positivity : 0 < 1/U^100).trans_le (hb w hw).1)
  have hd' : ∀ w ∈ band U (2*k), DifferentiableAt ℂ H w := fun w hw ↦
    hd w (by linarith [(band_re hU hw).1])
  refine ⟨H, he', ?_⟩
  intro s hs
  obtain ⟨z,hz',hseg,hsize,hclose⟩ := shift_point hU hs
  have hs' := hseg (left_mem_segment ℝ s z)
  refine ⟨hd' s hs', hne s hs', ?_⟩
  have hcomp : ‖H z‖ ≤ 2 * ‖H s‖ := by
    refine compare_on_segment (by positivity) hsize (fun w hw ↦ hd' w (hseg hw)) ?_
    intro w hw
    have h := (hb w (hseg hw)).2
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hne w (hseg hw)))] at h
    exact h
  have hz₁ : 1 < z.re := by rw [hz']; exact lt_add_of_pos_right _ (by positivity)
  have hze : z - 1 = H z * (riemannZeta z)⁻¹ := by
    rw [he' z hz₁, mul_assoc, mul_inv_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hz₁), mul_one]
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hne s hs'))]
  calc
    _ ≤ 3 * ‖z-1‖ := hclose
    _ = 3 * (‖H z‖ * ‖(riemannZeta z)⁻¹‖) := by rw [hze, norm_mul]
    _ ≤ 3 * ((2 * ‖H s‖) * (2 * U^200)) := by gcongr; exact hR z hz'
    _ = _ := by ring

/-- The quotient `ζ(2s) / ζ(s)` admits a nice extension on every band needed. -/
lemma nice_lio (hz : ZeroBound) (hr : RegBound) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop, Nice lioSeq T k := by
  suffices h : ∀ᶠ U : ℝ in atTop, Nice lioSeq (U^2) k by
    filter_upwards [Real.tendsto_sqrt_atTop.eventually h, eventually_ge_atTop (0:ℝ)]
      with T hT hT'
    rwa [Real.sq_sqrt hT'] at hT
  let C := ‖riemannZeta ((3/2:ℝ):ℂ)‖
  filter_upwards [zeta_reciprocal hz hr k, eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (12*C)] with U h hU hC
  have hu : 1 ≤ U := by linarith
  obtain ⟨H,he,hb⟩ := h
  refine ⟨fun s ↦ riemannZeta (2*s) * ((s-1)/H s), ?_, ?_⟩
  · intro s hs
    have hn := riemannZeta_ne_zero_of_one_lt_re hs
    have hne : s-1 ≠ 0 := sub_ne_zero.mpr (by intro h; simp [h] at hs)
    dsimp only
    rw [he s hs, ← lio_mul_zeta hs]
    field_simp
  · intro s hs
    obtain ⟨hd, hn, hnorm⟩ := hb s hs
    have hsr := (band_re (by nlinarith : 4 ≤ U^2) hs).1
    have hne : 2*s ≠ 1 := by
      intro h
      have : 1 < (2*s).re := by rw [two_mul, Complex.add_re]; linarith
      simp [h] at this
    constructor
    · have hdZ : DifferentiableAt ℂ (fun z ↦ riemannZeta (2*z)) s :=
        (differentiableAt_riemannZeta hne).comp (f:=fun z : ℂ ↦ 2*z) s (by fun_prop)
      exact hdZ.mul ((show DifferentiableAt ℂ (fun z ↦ z-1) s by fun_prop).div hd hn)
    · dsimp only
      rw [norm_mul]
      calc
        _ ≤ C * (12 * U^200) := mul_le_mul (zeta_double_bound hsr) hnorm
          (norm_nonneg _) (norm_nonneg _)
        _ = (12*C) * U^200 := by ring
        _ ≤ U^200 * U^200 := by gcongr; exact hC.trans (by
          simpa only [pow_one] using pow_le_pow_right₀ hu (by decide : 1 ≤ 200))
        _ = _ := by rw [← pow_add, ← pow_mul]

end E970.PN
