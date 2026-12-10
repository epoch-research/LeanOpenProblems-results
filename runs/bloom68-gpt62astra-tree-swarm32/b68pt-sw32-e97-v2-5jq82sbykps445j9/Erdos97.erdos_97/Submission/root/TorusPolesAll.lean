import Submission.Monodromy
/-! The real pole, and the three monodromy poles together. -/
namespace Torus97
open Polynomial Erdos97Palette
noncomputable section
set_option maxHeartbeats 0
set_option exponentiation.threshold 3000
private abbrev W : ℤ := 4*10^110
private abbrev d : ℤ := 10^250
private def den (v:ℕ) : ℤ := (W+v^2)*d^2
private def num (v:ℕ) (k:ℤ) : ℤ := (W+v^2)*k^2-2*(W-v^2)*d*k+den v
private def Den : ℤ := den 1 * den 2 * den 4 * den 8
private def Num (k:ℤ) : ℤ := num 1 k * num 2 k * num 4 k * num 8 k - Den
private def G (v:ℕ) (x:ℝ) : ℝ := x^2-2*TorusPoles.g v*x+1
private def F (x:ℝ) : ℝ := G 1 x*G 2 x*G 4 x*G 8 x-1
private theorem num_eq (v:ℕ) (k:ℤ) : (num v k:ℝ) = (den v:ℝ)*G v ((k:ℝ)/d) := by
  simp only [num,den,G,TorusPoles.g]
  push_cast
  have h : ((4:ℝ)*10^110+(v:ℝ)^2) ≠ 0 := by positivity
  field_simp [h]
private theorem total (k:ℤ) : (Num k:ℝ)= (Den:ℝ) * F ((k:ℝ)/d) := by
  simp only [Num,Int.cast_sub,Int.cast_mul,num_eq,F,Den];push_cast;ring
private theorem den_pos (v:ℕ) : 0 < den v := by unfold den; positivity
private theorem realPole : ∃ r:ℝ, F r = 0 ∧ |r - (apre 1 : ℝ)/10^250| ≤ 1 / (10:ℝ)^245 := by
  let k := apre 1
  let l : ℝ := ((k-1:ℤ):ℝ)/d
  let h : ℝ := ((k+1:ℤ):ℝ)/d
  have n0 : Num (k-1) < 0 := by decide +kernel
  have n1 : 0 < Num (k+1) := by decide +kernel
  have t0 := total (k-1)
  have t1 := total (k+1)
  change (Num (k-1):ℝ) = (Den:ℝ)*F l at t0
  change (Num (k+1):ℝ) = (Den:ℝ)*F h at t1
  have dd : (0:ℝ)<(Den:ℝ) := Int.cast_pos.mpr (mul_pos (mul_pos (mul_pos (den_pos 1) (den_pos 2)) (den_pos 4)) (den_pos 8))
  have h0 := Int.cast_lt (R:=ℝ).mpr n0
  have h1 := Int.cast_lt (R:=ℝ).mpr n1
  rw [t0,Int.cast_zero] at h0
  have lh : F l < 0 := neg_of_mul_neg_right h0 dd.le
  rw [t1,Int.cast_zero] at h1
  have rh : 0 < F h := pos_of_mul_pos_right h1 dd.le
  have hcont : Continuous F := by unfold F G; fun_prop
  have hh : l ≤ h := by dsimp [l,h];gcongr;omega
  obtain ⟨r,hr,hroot⟩ := intermediate_value_Icc hh hcont.continuousOn (show (0:ℝ) ∈ Set.Icc (F l) (F h) from ⟨lh.le,rh.le⟩)
  refine ⟨r,hroot,abs_le.mpr ⟨?_,?_⟩⟩
  · have hr' := hr.1; dsimp [l,k] at hr';push_cast at hr';linarith
  · have hr' := hr.2; dsimp [h,k] at hr';push_cast at hr';linarith

theorem getPoles : ∃ a : Fin 3 → ℂ, (∀ r,(p0 eps vs).eval (a r) = (p0 eps vs).eval 0) ∧
  (∀ r, ‖a r - poleApprox r‖ ≤ 1 / (10:ℝ)^245) ∧
  a 2 = star (a 0) ∧ (a 1).im = 0 := by
  obtain ⟨z,hz,hc,hb,ht⟩ := complex_poles
  obtain ⟨r,hr,hrb⟩ := realPole
  refine ⟨![z, (r:ℂ), star z], ?_, ?_, rfl, rfl⟩
  · intro i; fin_cases i
    · exact hz
    · rw [palette_base,palette_base]
      change TorusPoles.evalQ 1 r * TorusPoles.evalQ 2 r * TorusPoles.evalQ 4 r * TorusPoles.evalQ 8 r = _
      simp only [TorusPoles.evalQ,mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,zero_add,mul_one]
      norm_cast
      exact sub_eq_zero.mp hr
    · exact hc
  · intro i; fin_cases i
    · exact hb
    · change ‖(r:ℂ)-poleApprox 1‖ ≤ _
      have heq : poleApprox 1 = (((apre 1:ℝ)/10^250:ℝ):ℂ) := by apply Complex.ext <;>norm_num [poleApprox,apim]
      rw [heq,←Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs];exact hrb
    · exact ht
end
end Torus97
