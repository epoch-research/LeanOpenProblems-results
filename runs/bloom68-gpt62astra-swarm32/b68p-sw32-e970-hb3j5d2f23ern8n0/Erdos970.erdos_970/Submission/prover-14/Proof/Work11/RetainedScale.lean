import Submission.Proof.Work11.HeightLoss
import Submission.Proof.CRTPhase2

/-! # The actual primitive conductor and oscillation in a retained two-marker row

Uniform alternative for an unrenormalized arithmetic or real Fourier estimate. The
real branch uses a rounded Fourier matrix rather than a derivative test; in that
branch both side lengths after splitting into residue classes exceed the *square*
of the real oscillation parameter.
-/

namespace Retained11
open Real HeightLoss11
set_option linter.unusedSimpArgs false

abbrev m (v d : ℕ) (a u h : ℤ) := CRTPhase2.conductor (v*d) (h*CRTPhase2.delta v a u)

noncomputable abbrev size (v d P Q : ℕ) (u h : ℤ) : ℝ :=
  |(h:ℝ)*u/((v:ℝ)*d*P*Q)|

/-- With the actual (smaller) modulus and the reduced fraction, the stronger
square-spacing assumptions used by `RealRoundOne.pooled_poisson` also hold. -/
theorem arch_sq {X L H P Q M R F : ℝ}
    (z : Scale X L H) (b : Row X L H P Q M R F)
    (hm : M < X^(2/100:ℝ)) (hr : H^(1/10:ℝ) ≤ R) :
    1 ≤ F ∧ F^2 ≤ P/M ∧ F^2 ≤ Q/M ∧ 1/√F ≤ target H L := by
  have hx : 0 < X := by linarith [z.x_one]
  have hl : 0 < L := by linarith [z.l_low]
  have honeH := (one_le_pow₀ (n:=1000) (by linarith [z.l_low] : 1 ≤ L)).trans z.h_low
  have hH : 0 < H := by linarith
  have hr' := (Real.rpow_pos_of_pos hH _).trans_le hr
  have hf := (div_pos hr' (Real.rpow_pos_of_pos hH _)).trans_le b.f_lo
  have hp := (Real.rpow_pos_of_pos hx _).trans_le b.p_low
  have hq := (Real.rpow_pos_of_pos hx _).trans_le b.q_low
  have hM := b.m_pos
  have l0 := log_nonneg z.x_one
  have l1 := log_nonneg honeH
  have l2 := log_le_log (show 0 < L^1000 by positivity) z.h_low
  have l3 := log_le_log hH z.h_hi
  have l4 := log_le_log hl z.slow
  have l5 := log_le_log (Real.rpow_pos_of_pos hx _) b.p_low
  have l6 := log_le_log (Real.rpow_pos_of_pos hx _) b.q_low
  have l7 := log_le_log hM hm.le
  have l8 := log_le_log (Real.rpow_pos_of_pos hH _) hr
  have l9 := log_le_log hr' b.r_hi
  have l10 := log_le_log (div_pos hr' (Real.rpow_pos_of_pos hH _)) b.f_lo
  have l11 := log_le_log hf b.f_hi
  simp (disch := positivity) only [log_rpow, log_pow, log_mul, log_div, Nat.cast_ofNat] at l2 l3 l4 l5 l6 l7 l8 l10 l11
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply (Real.log_le_log_iff (by positivity) (by first | positivity | unfold target; positivity)).mp <;>
    simp (disch := positivity) only [log_one, log_pow, log_div, log_mul, log_rpow, log_sqrt, target, Nat.cast_ofNat] <;> linarith

/-- In our actual height interval `slow` from `HeightLoss11.Scale` is automatic;
there is no additional large-`X` onset. -/
theorem scale_of_height {X L H : ℝ} (hX : 1 ≤ X) (hL : 2 ≤ L) (hlo : L^1000 ≤ H)
    (hcap : H ≤ X^(1/1000:ℝ)) : Scale X L H := by
  have hx : 0 < X := by linarith
  have hl : 0 < L := by linarith
  have h := log_le_log (show 0 < L^1000 by positivity) (hlo.trans hcap)
  rw [log_pow, log_rpow hx] at h
  refine ⟨hX, hL, ?_, hlo, hcap⟩
  apply (log_le_log_iff hl (rpow_pos_of_pos hx _)).mp
  rw [log_rpow hx]
  norm_num at h
  linarith [log_nonneg hX]

/-- Insert the actual signed frequency, positive primitive conductor and signed center.
No conditions on the label `a` of `d` (e.g. reducedness or real size) are needed.
The two estimates returned after the frequency cap are the alternatives to feed to
arithmetic Abel summation and rounded real bilinear cancellation, respectively. -/
theorem mode_scales {X H L : ℝ} {P Q v d : ℕ} {a u h : ℤ}
    (z : Scale X L H) (hv : 0 < v) (hd : 0 < d) (hcop : IsCoprime u (v:ℤ))
    (hid : H = max 2 (max (v:ℝ) (|(u:ℝ)/v| /X)))
    (hP : X^(38/100:ℝ) ≤ P) (hQ : X^(14/100:ℝ) ≤ Q)
    (hcof : (d:ℝ) ≤ X*H^(1/100:ℝ)/(4*P*Q)) (hh : h ≠ 0)
    (hret : |(h:ℝ)| *(X/((d:ℝ)*P*Q)) ≤ H^(1/100:ℝ)*L) :
    |(h:ℝ)| ≤ H^(1/50:ℝ)*L ∧
    (arithLoss P Q (m v d a u h) (size v d P Q u h) ≤ 8*target H L ∨
     1 ≤ size v d P Q u h ∧ (size v d P Q u h)^2 ≤ (P:ℝ)/(m v d a u h) ∧
     (size v d P Q u h)^2 ≤ (Q:ℝ)/(m v d a u h) ∧
     1/√(size v d P Q u h) ≤ target H L) := by
  have : NeZero v := ⟨hv.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  have hx : 0 < X := by linarith [z.x_one]
  have hp := (rpow_pos_of_pos hx _).trans_le hP
  have hq := (rpow_pos_of_pos hx _).trans_le hQ
  have hv' : (0:ℝ) < v := Nat.cast_pos.mpr hv
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hM : 0 < m v d a u h := CRTPhase2.conductor_pos _ _
  have hMup : m v d a u h ≤ v*d := Nat.le_of_dvd (Nat.mul_pos hv hd) (CRTPhase2.conductor_dvd ..)
  have hMup' : (m v d a u h:ℝ) ≤ (v:ℝ)*d := by exact_mod_cast hMup
  have hml := CRTPhase2.conductor_lower_bound (d:=d) hcop hh a
  have hpos : 1 ≤ |(h:ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast (Int.natAbs_pos.mpr hh)
  have hs : |(h:ℝ)| *(|(u:ℝ)/v| /X)*(X/((d:ℝ)*P*Q)) = size v d P Q u h := by
    simp only [size, abs_div, abs_mul, abs_of_pos hv', abs_of_pos hd', abs_of_pos hp, abs_of_pos hq]
    field_simp
  obtain ⟨b, hmax⟩ := HeightLoss11.row_of_parameters (z := z) (M := (m v d a u h:ℝ))
    hid hP hQ (div_nonneg (abs_nonneg _) hx.le) (Nat.cast_pos.mpr hM) hd' hpos hcof rfl hret hMup' hml
  rw [hs] at b
  refine ⟨hmax, ?_⟩
  by_cases hlarge : X^(2/100:ℝ) ≤ (m v d a u h:ℝ)
  · exact .inl <| arith_of_large z b hlarge
  by_cases hsmall : |(u:ℝ)/v| /X < H^(1/10:ℝ)
  · exact .inl <| arith_of_smallR z b hsmall
  · exact .inr <| arch_sq z b (lt_of_not_ge hlarge) (le_of_not_gt hsmall)

/-- Absorb the literal Abel and rounded-Fourier constants at fixed `d,h`.
`N` is the norm of an entire two-marker sum, not the sum of its termwise norms. -/
theorem close_scales {N C P Q M F H L h : ℝ}
    (hC : 0 ≤ C) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hmode : arithLoss P Q M F ≤ 8*target H L ∨
      1 ≤ F ∧ F^2 ≤ P/M ∧ F^2 ≤ Q/M ∧ 1/√F ≤ target H L)
    (hmod : N ≤ P*Q*√(M/(P*Q)+1/P+1/Q+1/M) * (16*C*(1+F)^2/|h|))
    (hreal : 1 ≤ F → F^2 ≤ P/M → F^2 ≤ Q/M →
      N ≤ (243*P*Q/√F) * ((5/2)*C/|h|)) :
    N ≤ (608*C)*P*Q*(1/|h|)*H^(-(1/100):ℝ)*L^(-8:ℝ) := by
  rcases hmode with hb | ⟨hf, hpf, hqf, hb⟩
  · calc
      N ≤ _ := hmod
      _ = 16*C*P*Q*(1/|h|)*arithLoss P Q M F := by unfold arithLoss; ring
      _ ≤ 16*C*P*Q*(1/|h|)*(8*target H L) := by gcongr
      _ = 128*(C*P*Q*(1/|h|)*target H L) := by ring
      _ ≤ 608*(C*P*Q*(1/|h|)*target H L) := by unfold target; gcongr; norm_num
      _ = _ := by unfold target; ring
  · calc
      N ≤ _ := hreal hf hpf hqf
      _ = (1215/2)*(C*P*Q*(1/|h|))*(1/√F) := by ring
      _ ≤ (1215/2)*(C*P*Q*(1/|h|))*(target H L) := by gcongr
      _ = (1215/2)*(C*P*Q*(1/|h|)*target H L) := by ring
      _ ≤ 608*(C*P*Q*(1/|h|)*target H L) := by unfold target; gcongr; norm_num
      _ = _ := by unfold target; ring

end Retained11
