import Submission.LabelSetup

/-! # Quantitative calibration of the curvature, shift, and color parameters

Take `T=R⁴` curvature labels, bound each signed coefficient by `E=6R³`,
and use `m=R⁶` digit positions with maximum odd norm degree `<2d=2R³`.
There are `t=T L⁴` tags. For fixed accuracy first choose `L` for carry
smoothing and then `R` to dominate the remaining errors, including the
total `t`-fold entropy charge. -/
namespace Erdos66.Design

/-- Four-power greedy bound specialized to a fourth-power number of labels. -/
theorem word_bound {R : ℕ} (hR : 1 ≤ R) (w : LabelSetup.Word (R^4)) (h : ℕ) :
    |(Signs.full w.σ (R^4) h : ℝ)| ≤ 6*(R:ℝ)^3 := by
  have hb := w.bound h
  have hc : (Signs.full w.σ (R^4) h : ℝ)^4 ≤ 81*(1+2*((R:ℝ)^4)^2*(1+6*(R:ℝ)^4)) := by
    exact_mod_cast hb
  have hx : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have h₁ : 1 ≤ (R:ℝ)^12 := one_le_pow₀ hx
  have h₂ : (R:ℝ)^8 ≤ (R:ℝ)^12 := pow_le_pow_right₀ hx (by decide)
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [←abs_pow,abs_of_nonneg (by positivity)]
  nlinarith

/-- Fixed choices can make all three layer errors arbitrarily small. The
last inequality pays for the full tag-modulus factor in compressed profiles. -/
theorem exists_scales (ε C : ℝ) (hε : 0<ε) :
    ∃ L R : ℕ, 0 < L ∧ 0 < R ∧
      640/(L:ℝ)+32*(6*(R:ℝ)^3)/(R:ℝ)^4 ≤ ε ∧
      512*(4*(R:ℝ)^3) ≤ ε*(R:ℝ)^4 ∧
      ((R:ℝ)^4*(L:ℝ)^2*(L:ℝ)^2) * (C/(R:ℝ)^6) ≤ ε := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max (1280/ε) 1)
  have hL₁ : 1280/ε < (L:ℝ) := (le_max_left ..).trans_lt hL
  have hL₂ : (1:ℝ)<L := (le_max_right ..).trans_lt hL
  have hL₃ : 0<L := by exact_mod_cast zero_lt_one.trans hL₂
  obtain ⟨R,hR⟩ := exists_nat_gt (max 1 (max (2048/ε) ((L:ℝ)^4*C/ε)))
  have hR₁ : (1:ℝ) < R := (le_max_left ..).trans_lt hR
  have hR₂ := lt_of_le_of_lt (le_max_left (2048/ε) ((L:ℝ)^4*C/ε)) ((le_max_right ..).trans_lt hR)
  have hR₃ := lt_of_le_of_lt (le_max_right (2048/ε) ((L:ℝ)^4*C/ε)) ((le_max_right ..).trans_lt hR)
  have hR₄ : 0<(R:ℝ) := zero_lt_one.trans hR₁
  have h₆ := (div_lt_iff₀ hε).mp hL₁
  have h₇ := (div_lt_iff₀ hε).mp hR₂
  have h₈ := (div_lt_iff₀ hε).mp hR₃
  refine ⟨L,R,hL₃,by exact_mod_cast hR₄,?_,?_,?_⟩
  · have hL₄ : 640/(L:ℝ) ≤ ε/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hR₅ : 192/(R:ℝ) ≤ ε/2 := (div_le_iff₀ hR₄).mpr (by linarith)
    rw [show 32*(6*(R:ℝ)^3)/(R:ℝ)^4 = 192/R by field_simp; ring]
    linarith
  · calc
      _ = 2048 * (R:ℝ)^3 := by ring
      _ ≤ ((R:ℝ)*ε) * R^3 := by gcongr
      _ = _ := by ring
  · rw [show ((R:ℝ)^4*(L:ℝ)^2*(L:ℝ)^2) * (C/(R:ℝ)^6) = ((L:ℝ)^4*C)/(R:ℝ)^2 by field_simp]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ ε*R := by linarith
      _ ≤ ε*(R:ℝ)^2 := by gcongr; nlinarith

/-- The factor from the parity pair plus the unit overhead can be absorbed
by using the hash-size estimate with multiplier 16. -/
theorem log_palette {K : ℕ} (hK : 0<K) :
    1+Real.log ((4*K:ℕ):ℝ) ≤ Real.log ((16*K:ℕ):ℝ) := by
  have h₄ : 1 ≤ Real.log 4 := (Real.le_log_iff_exp_le (by norm_num)).mpr
      (Real.exp_one_lt_three.le.trans (by norm_num))
  calc
    _ ≤ Real.log 4 + Real.log ((4*K:ℕ):ℝ) := add_le_add h₄ le_rfl
    _ = _ := by rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; push_cast; ring

end Erdos66.Design
