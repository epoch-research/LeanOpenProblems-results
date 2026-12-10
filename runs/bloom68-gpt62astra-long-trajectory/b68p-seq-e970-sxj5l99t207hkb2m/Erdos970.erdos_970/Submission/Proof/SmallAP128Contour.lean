import Submission.Proof.SmallAP128Region
import Submission.Proof.SmallAP128Truncated

/-! Quantitative Cauchy shift for the regular logarithmic derivative.
The left side is estimated even by its whole height (the exponential pays it). -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter Metric MeasureTheory Kernel
open scoped Topology Classical Interval
noncomputable section

/-- Actual segments and the normalization used by arithmetic Perron. -/
theorem contour_shift {F : ℂ → ℂ} {x a c T B : ℝ} (x1 : 1 ≤ x) (ap : 0 < a) (ac : a ≤ c) (tp : 0 < T) (bp : 0 ≤ B)
    (reg : ∀ s : ℂ, a ≤ s.re → s.re ≤ c → |s.im| ≤ T → DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ B) :
    ‖perronIntegral F x c T‖ ≤ (2*(B*x^c/T)*(c-a)+(B*x^a/a)*(2*T))/(2*π) := by
  let G := fun s : ℂ => F s*((x:ℂ)^s/s); have xp := zero_lt_one.trans_le x1
  have hy : -T ≤ T := by linarith only [tp]
  have d : DifferentiableOn ℂ G (Set.uIcc a c ×ℂ Set.uIcc (-T) T) := by
    intro s hs; obtain ⟨hx,ht⟩ := hs; rw [Set.uIcc_of_le ac] at hx; rw [Set.uIcc_of_le hy] at ht
    have nz := Complex.ne_zero_of_re_pos (ap.trans_le hx.1)
    exact ((reg s hx.1 hx.2 (abs_le.mpr ht)).1.mul (((differentiableAt_id (x:=s)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr xp.ne'))).div differentiableAt_id nz)).differentiableWithinAt
  let H := fun u : ℝ => ∫ v in a..c,G (onLine v u)
  let V := fun v : ℝ => ∫ u in -T..T,G (onLine v u)
  have eqn : H (-T)-H T+Complex.I*V c-Complex.I*V a=0 := by
    simpa [smul_eq_mul,H,V,onLine] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn G ⟨a,-T⟩ ⟨c,T⟩ d
  have hbd (u : ℝ) (hu : |u|=T) : ‖H u‖ ≤ (B*x^c/T)*(c-a) := by
    have bound (w : ℝ) (hw : w∈Set.uIoc a c) : ‖G (onLine w u)‖ ≤ B*x^c/T := by
      rw [Set.uIoc_of_le ac] at hw; have e := (reg (onLine w u) (by simpa [onLine] using hw.1.le) (by simpa [onLine] using hw.2) (by simp [onLine,hu])).2
      have sz : T ≤ ‖onLine w u‖ := by simpa [onLine,hu] using Complex.abs_im_le_norm (onLine w u)
      dsimp only [G]; rw [norm_mul,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos xp,show (onLine w u).re=w by simp [onLine],←mul_div_assoc]
      exact div_le_div₀ (by positivity) (mul_le_mul e (rpow_le_rpow_of_exponent_le x1 hw.2) (rpow_nonneg xp.le _) bp) tp sz
    exact (intervalIntegral.norm_integral_le_of_norm_le_const bound).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr ac)])
  have vbd : ‖V a‖ ≤ (B*x^a/a)*(2*T) := by
    have bound (u : ℝ) (hu : u∈Set.uIoc (-T) T) : ‖G (onLine a u)‖ ≤ B*x^a/a := by
      rw [Set.uIoc_of_le hy] at hu; have e := (reg (onLine a u) (by simp [onLine]) (by simpa [onLine] using ac) (by simpa [onLine] using abs_le.mpr ⟨hu.1.le,hu.2⟩)).2
      have sz : a ≤ ‖onLine a u‖ := by simpa [onLine] using Complex.re_le_norm (onLine a u)
      dsimp only [G]; rw [norm_mul,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos xp,show (onLine a u).re=a by simp [onLine],←mul_div_assoc]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right e (rpow_nonneg xp.le _)) ap sz
    exact (intervalIntegral.norm_integral_le_of_norm_le_const bound).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hy)]; ring)
  have eq' : Complex.I*V c=(H T-H (-T))+Complex.I*V a := by linear_combination eqn
  have b := norm_add_le (H T-H (-T)) (Complex.I*V a); rw [←eq',norm_mul,norm_mul,Complex.norm_I,one_mul,one_mul] at b
  have vin := b.trans (add_le_add ((norm_sub_le ..).trans (add_le_add (hbd T (abs_of_pos tp)) (hbd (-T) (by simp [abs_of_pos tp])))) vbd)
  change ‖((2*π:ℝ):ℂ)⁻¹*V c‖ ≤ _; rw [norm_mul,norm_inv,Complex.norm_of_nonneg (by positivity),←div_eq_inv_mul]; apply div_le_div_of_nonneg_right _ (by positivity)
  exact vin.trans_eq (by ring)

theorem logField_diff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (nz : regularL χ s≠0) : DifferentiableAt ℂ (logField χ) s :=
  by
  have a := (Complex.analyticOnNhd_univ_iff_differentiable.mpr (regular_diff χ)) s (Set.mem_univ _)
  exact a.deriv.differentiableAt.neg.div (regular_diff χ s) nz

end
end Erdos970.Research.SmallAP128
