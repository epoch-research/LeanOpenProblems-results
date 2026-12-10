import Submission.Proof.Profile4.TestRegular
import Submission.Proof.Profile4.Actual
import Submission.Proof.Profile4.Ideal

/-! # Elementary quantitative transfer on the actual primes

All constants below are uniform over both endpoint conventions of the cutoff.
The shape parameter is the inverse of the last scaled prime logarithm `r`.
No prime number theorem for Liouville, or sharp error form of the PNT, enters.
-/
set_option autoImplicit false
noncomputable section
namespace Profile4
open Real Set Filter MeasureTheory Finset
open scoped Topology

theorem Q_two_Hc_error : ∃ C ≥ (0 : ℝ), ∀ (b cl : Bool) {L r : ℝ},
    0 < L → 0 < r → r ≤ (cut b)⁻¹ →
    |Q 2 cl L r (Hc (!b)) - Hc b r⁻¹| ≤ C*r^2/L := by
  obtain ⟨M,hM,hq⟩ := quad_error
  obtain ⟨K,hK,hreg⟩ := regular_qtest_Hc
  refine ⟨2*M*K, by positivity, fun b cl L r hL hr hc ↦ ?_⟩
  rw [Q_eq_quad 2 cl hL, ← iq_qtest_eq_Hc b hr hc]
  exact hq cl 1 hK hL hr.le (hreg 2 (by decide) _ _ hr.le (hc.trans (by cases b <;> norm_num)))

theorem quad_gtest_error : ∃ C ≥ (0 : ℝ), ∀ (b cl : Bool) {L r : ℝ},
    0 < L → 0 < r → r ≤ (cut b)⁻¹ →
    |quad cl L r (gtest (!b)) + r⁻¹*(G b r⁻¹-1)| ≤ C*r^2/L := by
  obtain ⟨M,hM,hq⟩ := quad_error
  obtain ⟨K,hK,hreg⟩ := regular_gtest
  refine ⟨2*M*K, by positivity, fun b cl L r hL hr hc ↦ ?_⟩
  simpa only [iq_gtest b hr hc, neg_mul, sub_neg_eq_add] using
    hq cl 1 hK hL hr.le (hreg (!b) r hr.le (hc.trans (by cases b <;> norm_num)))

theorem Q_bar_error : ∃ C ≥ (0 : ℝ), ∀ j ≤ 3, ∀ (cl : Bool) {L r : ℝ},
    0 < L → 0 ≤ r → r ≤ 1/2 →
    |Q j cl L r bar - iq r (qtest j bar)| ≤ C*r/L := by
  obtain ⟨M,hM,hq⟩ := quad_error
  obtain ⟨K,hK,hreg⟩ := regular_bar
  refine ⟨2*M*K, by positivity, fun j hj cl L r hL hr hc ↦ ?_⟩
  rw [Q_eq_quad j cl hL]
  simpa only [zero_add, pow_one] using hq cl 0 hK hL hr (hreg j hj _ hr hc)

theorem Q_bar_upper : ∃ C ≥ (0 : ℝ), ∀ j ≤ 3, ∀ (cl : Bool) {L r : ℝ},
    0 < L → 0 ≤ r → r ≤ 1/2 →
    Q j cl L r bar ≤ r^2/(2*(1-r)^2)+C*r/L := by
  obtain ⟨C,hC,hq⟩ := Q_bar_error
  refine ⟨C,hC,fun j hj cl L r hL hr hc ↦ ?_⟩
  have h := (abs_le.mp (hq j hj cl hL hr hc)).2
  linarith [iq_qtest_bar_le hj hr hc]

/-- One elementary estimate suffices to control the auxiliary `bar` at large shape. -/
theorem Q_bar_contraction : ∃ U₀ > (0 : ℝ), ∀ j ≤ 3, ∀ (cl : Bool) {L r : ℝ},
    0 < L → 0 < r → r ≤ 1/16 → U₀ ≤ L*r →
    Q j cl L r bar ≤ (3/4)*bar r⁻¹ := by
  obtain ⟨C,hC,hq⟩ := Q_bar_upper
  refine ⟨16*(C+1),by positivity,fun j hj cl L r hL hr hc hU ↦ ?_⟩
  have h := hq j hj cl hL hr.le (by linarith)
  have h1 : C*r/L ≤ r^2/16 := by apply (div_le_iff₀ hL).2; nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hU)]
  have h2 : r^2/(2*(1-r)^2) ≤ (128/225)*r^2 := by
    have hh : 225/256 ≤ (1-r)^2 := by nlinarith [sq_nonneg (r-1/16)]
    rw [div_le_iff₀ (by positivity : (0:ℝ)<2*(1-r)^2)]
    nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hh)]
  have hbar : bar r⁻¹ = r^2 / (1+r)^2 := by
    simp only [bar]; field_simp; ring
  have h3 : (256/289)*r^2 ≤ r^2/(1+r)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 1+r))]
    have hh : (1+r)^2 ≤ 289/256 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 17/16 + (1+r) by linarith)]
    nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hh)]
  rw [hbar]
  linarith [sq_nonneg r]

end Profile4
