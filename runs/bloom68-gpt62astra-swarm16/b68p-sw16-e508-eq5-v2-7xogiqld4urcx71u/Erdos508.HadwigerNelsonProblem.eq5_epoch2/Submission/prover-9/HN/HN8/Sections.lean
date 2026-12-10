import Submission.HN.HN8.TwoList

/-! Explicit local sheet of a sum of unit vectors. Algebra adapted from the
R5Geometry construction. The square-root formula is continuous at any regular
input; no measurable choice of local inverses is needed. -/
noncomputable section
namespace HN8
open Filter Topology ComplexConjugate Set MeasureTheory
open scoped Real

private def reg (w : ℂ) := 0 < ‖w‖ ∧ ‖w‖ < 2
private def ht (w : ℂ) := Real.sqrt (1 / ‖w‖^2 - 1/4)
private def Br (s : ℝ) (w : ℂ) := w * Complex.mk (1/2) (s * ht w)
private theorem norm_Br {s : ℝ} (hs : s^2=1) {w:ℂ} (hw:reg w) : ‖Br s w‖ = 1 := by
  have hp := pow_pos hw.1 2
  have hb := (sq_lt_sq₀ hw.1.le (by norm_num : (0:ℝ) ≤ 2)).2 hw.2
  have h0 : (1:ℝ)/4 ≤ 1/‖w‖^2 := (div_le_div_iff₀ (by norm_num) hp).2 (by nlinarith)
  have hh : ht w ^2=1/‖w‖^2-1/4 := Real.sq_sqrt (sub_nonneg.mpr h0)
  have h : ‖w‖^2*((1/2:ℝ)^2+(s*ht w)^2)=1 := by rw [mul_pow,hs,one_mul,hh]; field_simp [hw.1.ne']; ring
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Br, Complex.normSq_mul, Complex.normSq_eq_norm_sq w, Complex.normSq_mk]
  nlinarith only [h]

private theorem br_sub (s : ℝ) (w : ℂ) : w-Br s w=Br (-s) w := by
  unfold Br; simp only [Complex.mk_eq_add_mul_I]; push_cast; ring

private theorem coords (v : Circle) {w : ℂ} (h : w ≠ 0) (hd : ‖w-(v:ℂ)‖=1) :
    ((v:ℂ)/w).re=1/2 ∧ ((v:ℂ)/w).im^2=1/‖w‖^2-1/4 := by
  have hq : ‖(v:ℂ)/w‖=1/‖w‖ := by rw [norm_div, v.norm_coe]
  have hq' : ‖1 - (v:ℂ)/w‖=1/‖w‖ := by
    rw [← div_self h, ← sub_div, norm_div,hd]
  have hh : Complex.normSq (1 - (v:ℂ)/w)=Complex.normSq ((v:ℂ)/w) := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hq,hq']
  rw [Complex.normSq_sub] at hh
  simp only [Complex.normSq_one, one_mul, Complex.conj_re] at hh
  have hre : ((v:ℂ)/w).re=1/2 := by linarith
  refine ⟨hre,?_⟩
  have hh' := Complex.sq_norm_sub_sq_re ((v:ℂ)/w)
  rw [hq,hre,div_pow,one_pow] at hh'; linarith

theorem unit_section_property : SectionProperty := by
  classical
  intro v w hd hI
  have hw : w ≠ 0 := by rintro rfl; simp at hI
  have hp := norm_pos_iff.mpr hw
  have hi : ((v:ℂ)/w).im ≠ 0 := by
    intro hi
    rw [Complex.div_im, ← sub_div] at hi
    have hz := (div_eq_zero_iff.mp hi).resolve_right (Complex.normSq_pos.mpr hw).ne'
    apply hI
    simp only [Complex.mul_im, Complex.conj_im, Complex.conj_re]
    linarith
  obtain ⟨hre,him⟩ := coords v hw hd
  have hlt : (1:ℝ)/4 < 1/‖w‖^2 := by linarith [sq_pos_of_ne_zero hi]
  have hnr := (div_lt_div_iff₀ (by norm_num : (0:ℝ)<4) (pow_pos hp 2)).mp hlt
  have hreg : reg w := ⟨hp,(sq_lt_sq₀ hp.le (by norm_num : (0:ℝ)≤2)).mp (by nlinarith)⟩
  let s : ℝ := if 0 ≤ ((v:ℂ)/w).im then 1 else -1
  have hs : s^2=1 := by dsimp [s]; split_ifs <;> norm_num
  have ha : ht w=|((v:ℂ)/w).im| := by rw [ht,← him, Real.sqrt_sq_eq_abs]
  have hc : Complex.mk (1/2) (s*ht w)=(v:ℂ)/w := by
    apply Complex.ext
    · exact hre.symm
    · change s*ht w=((v:ℂ)/w).im
      rw [ha]; dsimp [s]; split_ifs with h
      · rw [abs_of_nonneg h,one_mul]
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hb : Br s w=(v:ℂ) := by rw [Br,hc,mul_comm,div_mul_cancel₀ _ hw]
  let F (e : ℂ) : Circle := if h : reg (w+e) then
    ⟨Br s (w+e),mem_sphere_zero_iff_norm.mpr (norm_Br hs h)⟩ else v
  have hzero : reg (w+0) := by simpa using hreg
  have F0 : F 0=v := Circle.ext (by simp [F,hreg,hb])
  have hU : IsOpen {z | reg z} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hnear : ∀ᶠ e in 𝓝 (0:ℂ), reg (w+e) := (hU.preimage (continuous_const.add (continuous_id : Continuous (id : ℂ → ℂ)))).mem_nhds (x := 0) hzero
  have hlocal : ∀ᶠ e in 𝓝 (0:ℂ), (F e:ℂ)=Br s (w+e) := hnear.mono fun e (he : reg (w+e)) ↦ by simp [F,he]
  have hc' : ContinuousAt (fun e ↦ Br s (w+e)) 0 := by
    simp only [Br,Complex.mk_eq_add_mul_I,ht]; fun_prop (disch := simpa using hw)
  refine ⟨F,F0,(IsInducing.subtypeVal (t:=Metric.sphere (0:ℂ) 1)).continuousAt_iff.mpr
      (hc'.congr_of_eventuallyEq hlocal),?_⟩
  filter_upwards [hlocal,hnear] with e he hE
  rw [he,br_sub]; exact norm_Br (by simpa using hs : (-s)^2=1) hE

/-- A genuine finite result: the two-circle obstruction, regular lift and
measure transference together prohibit lists of size at least three on an arc
set of positive measure. -/
theorem rim_card_le_two (x : ℂ) (C : ℂ → Fin 5)
    (hC : ∀ z z', ‖z-z'‖=1 → C z ≠ C z') (L : ℝ → Finset (Fin 5))
    (hL : ∀ T, NullMeasurableSet (L ⁻¹' {T}) volume)
    (h : ∀ᵐ p : ℝ × ℝ, C (x + phase p.1 + phase p.2) ∉ L p.1)
    (J : Set ℝ) (hJ : MeasurableSet J) (hfin : volume J ≠ ⊤) :
    ∀ᵐ θ ∂volume.restrict J, (L θ).card ≤ 2 := by
  apply ae_card_le_two_of_sections unit_section_property x C hC L hL _ J hJ hfin
  simpa only [add_assoc,angleSum] using h

end HN8
