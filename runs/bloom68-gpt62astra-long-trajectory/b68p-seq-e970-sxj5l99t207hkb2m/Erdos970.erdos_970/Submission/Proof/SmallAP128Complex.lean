import Submission.Proof.SmallAP128RealAxis
import Submission.Proof.SmallAP128Twist

/-! Eliminate *all* non-real characters uniformly, at the log-harmonic scale.
Powers below are deliberately wasteful to keep the `3,4,1` argument explicit. -/
namespace Erdos970.Research.SmallAP128
open Real Finset
noncomputable section

/-- Uniform small real shift used both by the three-factor and four-factor products. -/
theorem tiny_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (chi : χ≠1) :
    let A := 1000+log q; let h : ℝ := 1/A^28
    ‖χ.LFunction (1+(h:ℂ))-χ.LFunction 1‖ ≤ 1/(2*A^22) := by
  dsimp only
  let A := 1000+log (q:ℝ)
  have Al : 1000≤A := by dsimp [A]; linarith only [log_natCast_nonneg q]
  have Ap : 0<A := by linarith
  have A1 : 1≤A := by linarith
  have qp := NeZero.pos q; have qr : (1:ℝ)≤q := Nat.one_le_cast.mpr qp
  have qpos : (0:ℝ)<q := Nat.cast_pos.mpr qp
  let h := 1/A^28
  have hp : 0<h := by dsimp [h]; positivity
  let m := ⌈(q:ℝ)*A^28⌉₊
  have raw : (q:ℝ)*A^28 ≤ m := Nat.le_ceil _
  have exactCap : (m:ℝ) ≤ 2*(q*A^28) := by
    apply (Nat.ceil_lt_add_one (mul_nonneg qpos.le (pow_nonneg Ap.le _))).le.trans
    linarith only [one_le_mul_of_one_le_of_one_le qr (one_le_pow₀ (n:=28) A1)]
  have mp : (0:ℝ) < m := (mul_pos qpos (pow_pos Ap _)).trans_le raw
  have l := log_le_log mp exactCap
  rw [log_mul (by norm_num : (2:ℝ)≠0) (by positivity),log_mul qpos.ne' (pow_ne_zero _ Ap.ne'), log_pow] at l
  have logBound : log m ≤ 30*A := by
    norm_num only [Nat.cast_ofNat] at l
    linarith only [l,log_le_sub_one_of_pos Ap,log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)),show log q ≤ A by dsimp [A]; linarith,Al]
  have rm : 4*(q:ℝ)/(m+1:ℕ) ≤ 4*h := by
    dsimp only [h]; rw [div_le_iff₀ (by positivity),mul_one_div,div_mul_eq_mul_div,le_div_iff₀ (pow_pos Ap _)]; push_cast
    linarith only [raw]
  have D := L_shift χ chi hp m
  have step : ‖χ.LFunction (1+(h:ℂ)) - χ.LFunction 1‖ ≤ 1000*A^2*h := by
    have lb : 1+log m ≤ 31*A := by linarith only [A1,logBound]
    have eq := mul_le_mul lb logBound (log_natCast_nonneg m) (by positivity)
    apply D.trans; apply (add_le_add rm (mul_le_mul_of_nonneg_left eq hp.le)).trans
    have two := one_le_pow₀ (n:=2) A1
    nlinarith only [mul_le_mul_of_nonneg_right two hp.le,hp]
  change _≤1/(2*A^22)
  apply step.trans
  dsimp only [h]; field_simp
  have spp : 2000≤A^4 := by nlinarith only [mul_le_mul Al Al (by norm_num) (by linarith : 0≤A),pow_le_pow_right₀ A1 (show 2≤4 by decide)]
  linarith only [spp]

/-- No zero-location or quantitative nonvanishing premise. A non-real
Dirichlet character has `1/|L(1,χ)| ≤ 2(1000+log q)^22`. -/
theorem nonreal_L_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (nr : χ^2 ≠ 1) :
    1/(2*(1000+log q)^22) ≤ ‖χ.LFunction 1‖ := by
  let A := 1000+log (q:ℝ)
  have Al : 1000≤A := by dsimp [A]; linarith only [log_natCast_nonneg q]
  have Ap : 0<A := by linarith
  have A1 : 1≤A := by linarith
  have chi : χ≠1 := by rintro rfl; simp at nr
  let h := 1/A^28
  have hp : 0<h := by dsimp [h]; positivity
  let U := ‖χ.LFunction (1+(h:ℂ))‖
  have P := χ.norm_LFunction_product_ge_one hp 0
  simp only [Complex.ofReal_zero,mul_zero,add_zero,norm_mul,norm_pow,DirichletCharacter.LFunctionTrivChar] at P
  have z := right_absolute_cap (1:DirichletCharacter ℂ q) (by linarith : 1<1+h)
  have t := right_nonprincipal_cap (χ^2) nr (by linarith : 1<1+h)
  push_cast at z t
  rw [show 1+h-1=h by ring,show 1/h=A^28 by simp [h]] at z
  have b₀ : ‖(1:DirichletCharacter ℂ q).LFunction (1+(h:ℂ))‖ ≤ 2*A^28 := z.trans (by linarith only [one_le_pow₀ (n:=28) A1])
  have b₂ : ‖(χ^2).LFunction (1+(h:ℂ))‖ ≤ A := t.trans (by dsimp only [A]; linarith)
  have ub : 1 ≤ (2*A^28)^3 * U^4 * A := by
    apply P.trans; gcongr
  have ulow : 1/A^22 ≤ U := by
    by_contra! weak
    have bd := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) weak.le 4) (by positivity : 0≤(2*A^28)^3))
    have bill := ub.trans (mul_le_mul_of_nonneg_right bd Ap.le)
    have eq : (2*A^28)^3 * (1/A^22)^4 * A = 8/A^3 := by field_simp; ring
    rw [eq,le_div_iff₀ (pow_pos Ap _)] at bill
    linarith only [bill,show 1000≤A^3 by exact Al.trans (le_self_pow₀ A1 (by decide : 3≠0))]
  have res := tiny_shift χ chi
  change ‖χ.LFunction (1+(h:ℂ)) - χ.LFunction 1‖ ≤ 1/(2*A^22) at res
  have tri := norm_le_norm_sub_add (χ.LFunction (1+(h:ℂ))) (χ.LFunction 1)
  change 1/(2*A^22)≤_
  change U≤_ at tri
  linarith only [ulow,tri,res,show 1/A^22=2*(1/(2*A^22)) by field_simp]

/-- Uniform complex-character prime sum in a polynomial of log conductor,
independent of *both* endpoints and with no L-value in the conclusion. -/
theorem nonreal_primeTwist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (nr : χ^2≠1) (X : ℕ) :
    ‖primeTwist χ X‖ ≤ powerCost + 16*(1000+log q)^24 := by
  let A := 1000+log (q:ℝ); have Ap : 0<A := by dsimp [A]; positivity
  have chi : χ≠1 := by rintro rfl; simp at nr
  have H := nonreal_L_lower χ nr
  have hA : conductorLog q ≤ A := by dsimp [conductorLog,A]; linarith
  apply (primeTwist_bound χ chi X).trans; gcongr 1
  calc _ ≤ (8*A^2)/(1/(2*A^22)) := div_le_div₀ (by positivity) (by gcongr; linarith only [conductorLog_ge q]) (by positivity) H
       _ = _ := by dsimp only [A]; field_simp; ring

end
end Erdos970.Research.SmallAP128
