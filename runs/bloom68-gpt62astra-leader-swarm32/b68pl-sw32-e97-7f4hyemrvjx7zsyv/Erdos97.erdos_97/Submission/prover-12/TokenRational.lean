import Mathlib

namespace Tok9

open Filter Complex Topology

noncomputable section

def normal (s : ℝ) : ℂ := 1 - (s : ℂ) * I

def lowFac (n : ℂ) (η lam e x : ℝ) : ℂ :=
  let w : ℂ := ↑(e*x/(2*η))
  (1 - ((lam*η:ℝ):ℂ)*n*e^2 +
    (2*η*n-1-((lam*η:ℝ):ℂ)*n*e^2)*(I*w))/(1-I*w)

@[simp] theorem normal_re (s : ℝ) : (normal s).re = 1 := by simp [normal]

theorem normal_ne (s : ℝ) : normal s ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simpa using this

private theorem den_ne (w : ℝ) : 1 - I * (w : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simpa using this

private theorem cancel_rat {w z : ℝ} {a c b : ℂ}
    (h : b*a^2-1+I*(b*a*c+1)*((w:ℂ)+z)+(1-b*c^2)*(w:ℂ)*z=0) :
    b*((a+c*(I*(w:ℂ)))/(1-I*(w:ℂ)))*((a+c*(I*(z:ℂ)))/(1-I*(z:ℂ)))=1 := by
  field_simp [den_ne]
  linear_combination h + (b*c^2-1)*(w:ℂ)*z*Complex.I_sq

private theorem symm_factor_eq {a c b u v : ℂ} {η e x y z p s : ℝ}
    (hx : x + y = -s + e * z) (hy : x * y = p) (hη : η ≠ 0)
    (hU : u = I * (b*a*c+1) / (2*(η:ℂ)))
    (hV : v = (1-b*c^2) / (4*(η:ℂ)^2))
    (hw : b*a^2-1 - (e:ℂ)*u*s + (e:ℂ)^2 * (u*z+v*p) = 0) :
    b*((a+c*(I*(↑(e*x/(2*η):ℝ):ℂ)))/(1-I*(↑(e*x/(2*η):ℝ):ℂ)))*
      ((a+c*(I*(↑(e*y/(2*η):ℝ):ℂ)))/(1-I*(↑(e*y/(2*η):ℝ):ℂ))) = 1 := by
  have hn : (η:ℂ) ≠ 0 := by exact_mod_cast hη
  have hx' : (x:ℂ) + y = -(s:ℂ) + e*z := by exact_mod_cast hx
  have hy' : (x:ℂ) * y = (p:ℂ) := by exact_mod_cast hy
  have key : b*a^2-1 + (e:ℂ)*u*((x:ℂ)+y) + (e:ℂ)^2*v*((x:ℂ)*y)=0 := by
    rw [hx',hy']; linear_combination hw
  apply cancel_rat
  rw [hU,hV] at key
  push_cast
  convert key using 1 <;> ring

private theorem lin_solve {U V W : ℝ → ℂ} {k z : ℝ}
    (hU : ContinuousAt U 0) (hV : ContinuousAt V 0) (hW : ContinuousAt W 0)
    (hu : U 0 = I) (hv : (V 0).re = -k) (hw : (W 0).re = z) (hk : k ≠ 0) :
    ∃ v p : ℝ → ℝ, ContinuousAt v 0 ∧ ContinuousAt p 0 ∧ p 0 = z/k ∧
    ∀ᶠ (e : ℝ) in 𝓝 (0:ℝ), W e + U e * (v e) + V e * (p e) = 0 := by
  let det (e : ℝ) := (U e).re * (V e).im - (U e).im * (V e).re
  let v (e : ℝ) := ((V e).re*(W e).im-(V e).im*(W e).re)/det e
  let p (e : ℝ) := ((U e).im*(W e).re-(U e).re*(W e).im)/det e
  have hd0 : det 0 = k := by simp [det, hu, hv]
  have hd : ContinuousAt det 0 := by dsimp [det]; fun_prop
  have hdn : det 0 ≠ 0 := hd0 ▸ hk
  refine ⟨v,p,?_,?_,?_,?_⟩
  · dsimp [v]; fun_prop (disch := assumption)
  · dsimp [p]; fun_prop (disch := assumption)
  · simp [p,hu,hw,hd0]
  · filter_upwards [hd.eventually_ne hdn] with e he
    apply Complex.ext <;> simp [mul_re, mul_im, v, p] <;> field_simp [he] <;> dsimp [det] <;> ring

/-- Given a four-stage product jet, close it by two circle factors of a common
    prescribed radius, with the indicated limiting logarithmic derivatives. -/
theorem lowClosure {s η K D S Q : ℝ}
    (hη : 0 < η) (hk : 0 < 1-1/η)
    (hdisc : 0 < 2*D-2*K*Q/(1-1/η)-S^2)
    {B2 : ℝ → ℂ} (hc : ContinuousAt B2 0)
    (hB0 : B2 0 = -(normal s)*↑((1-K)*Q/2:ℝ) - (normal s)^2*↑((S^2-Q)/2:ℝ)) :
    ∃ x y : ℝ → ℝ,
      ContinuousAt x 0 ∧ ContinuousAt y 0 ∧
      x 0 = (-S + Real.sqrt (2*D-2*K*Q/(1-1/η)-S^2))/2 ∧
      y 0 = (-S - Real.sqrt (2*D-2*K*Q/(1-1/η)-S^2))/2 ∧
      ∀ᶠ (e : ℝ) in 𝓝 (0:ℝ),
        (1+(e:ℂ)*I*(normal s)*S+(e:ℂ)^2*B2 e)*
        lowFac (normal s) η ((1-1/η)*D/(4*η)) e (x e)*
        lowFac (normal s) η ((1-1/η)*D/(4*η)) e (y e) = 1 := by
  let n : ℂ := normal s
  let k : ℝ := 1-1/η
  let lam := k*D/(4*η)
  let c : ℂ := ↑(lam*η) * n
  let C0 : ℂ := 2*η*n-1
  let B (e:ℝ) : ℂ := 1+(e:ℂ)*I*n*S+(e:ℂ)^2*B2 e
  let A (e:ℝ) : ℂ := 1-c*(e:ℂ)^2
  let C (e:ℝ) : ℂ := C0-c*(e:ℂ)^2
  let U (e:ℝ) : ℂ := I*(B e*A e*C e+1)/(2*(η:ℂ))
  let V (e:ℝ) : ℂ := (1-B e*C e^2)/(4*(η:ℂ)^2)
  let U1 (e:ℝ) : ℂ := I/(2*(η:ℂ))*((I*n*S+(e:ℂ)*B2 e)*A e*C e-c*e*(C0+A e))
  let W (e:ℝ) : ℂ := B2 e+B e*(-2*c+c^2*(e:ℂ)^2)-S*U1 e
  have hη' : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hn : n ≠ 0 := normal_ne s
  have hnr : n.re = 1 := normal_re s
  have hBz : B 0 = 1 := by simp [B]
  have hAz : A 0 = 1 := by simp [A]
  have hCz : C 0 = C0 := by simp [C]
  have hBc : ContinuousAt B 0 := by dsimp [B]; fun_prop
  have hAc : ContinuousAt A 0 := by dsimp [A]; fun_prop
  have hCc : ContinuousAt C 0 := by dsimp [C]; fun_prop
  have hUc : ContinuousAt U 0 := by dsimp [U]; fun_prop
  have hVc : ContinuousAt V 0 := by dsimp [V]; fun_prop
  have hU1c : ContinuousAt U1 0 := by dsimp [U1]; fun_prop
  have hWc : ContinuousAt W 0 := by dsimp [W]; fun_prop
  have hU0 : U 0/n = I := by
    simp only [U, hBz, hAz, hCz, one_mul, C0]
    field_simp [hη', hn]; ring
  have hV0 : V 0/n = (1/(η:ℂ)-n) := by
    simp only [V, hBz, hCz, one_mul, C0]
    field_simp [hη', hn]; ring
  have hVr : (V 0/n).re = -k := by
    rw [hV0, show 1/(η:ℂ)=↑(1/η:ℝ) by push_cast; rfl]
    simp [k, hnr]
  have hU10 : U1 0 = -n*C0*S/(2*(η:ℂ)) := by
    simp only [U1, hAz, hCz, ofReal_zero, zero_mul, add_zero, mul_one, mul_zero, sub_zero]
    linear_combination n*C0*S/(2*(η:ℂ))*Complex.I_sq
  have hW0 : W 0/n = -(↑((1-K)*Q/2:ℝ):ℂ) - n*↑((S^2-Q)/2:ℝ) - 2*↑(lam*η:ℝ) +
      (n-1/(2*(η:ℂ)))*↑(S^2:ℝ) := by
    simp only [W,hB0,hU10,hBz,C0,ofReal_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,add_zero,one_mul,c]
    change (-n * _ - n^2 * _ + _ - _)/n = _
    field_simp [hη',hn]; push_cast; ring
  have hWr : (W 0/n).re = (K*Q+k*S^2-k*D)/2 := by
    rw [hW0];
    have hR : (1/(2*(η:ℂ))) = ↑(1/(2*η):ℝ) := by push_cast; rfl
    rw [hR]; simp only [sub_re, add_re, neg_re, ofReal_re, mul_re, ofReal_im, mul_zero, sub_zero, hnr,
      Complex.re_ofNat, one_mul]
    dsimp [k,lam]
    field_simp [hη.ne']; ring
  obtain ⟨v,p,hvc,hpc,hp0,hlin⟩ := lin_solve
    (U:=fun e=>U e/n) (V:=fun e=>V e/n) (W:=fun e=>W e/n)
    (hUc.div_const n) (hVc.div_const n) (hWc.div_const n) hU0 hVr hWr hk.ne'
  let b (e:ℝ) := -S+e*v e
  let E (e:ℝ) := b e^2-4*p e
  have hbc : ContinuousAt b 0 := by dsimp [b]; fun_prop
  have hEc : ContinuousAt E 0 := by dsimp [E]; fun_prop
  have hE0 : E 0 = 2*D-2*K*Q/k-S^2 := by
    simp only [E,b,zero_mul,add_zero,hp0]
    have hk' : k ≠ 0 := hk.ne'
    field_simp [hk']; ring
  have hEpos : 0 < E 0 := hE0 ▸ hdisc
  let x (e:ℝ) := (b e+Real.sqrt (E e))/2
  let y (e:ℝ) := (b e-Real.sqrt (E e))/2
  refine ⟨x,y,?_,?_,?_,?_,?_⟩
  · dsimp [x]; fun_prop
  · dsimp [y]; fun_prop
  · simp [x,b,hE0,k]
  · simp [y,b,hE0,k]
  · filter_upwards [hEc.eventually (lt_mem_nhds hEpos),hlin] with e he hlin
    have hs : x e+y e = -S+e*v e := by dsimp [x,y,b]; ring
    have hxy : x e*y e = p e := by
      have hsq := Real.sq_sqrt (le_of_lt he)
      dsimp [x,y]; dsimp [E] at hsq ⊢; nlinarith
    have hlin' : W e + U e * (v e) + V e * (p e) = 0 := by
      field_simp [hn] at hlin
      linear_combination hlin
    have hUe : U e = I*n+(e:ℂ)*U1 e := by
      dsimp [U,U1,B,A,C,C0]
      field_simp [hη']; ring
    have hw : B e*A e^2-1 - (e:ℂ)*U e*S + (e:ℂ)^2*(U e*v e+V e*p e) = 0 := by
      rw [show U e * ↑(v e) + V e * ↑(p e) = -W e by linear_combination hlin']
      rw [hUe]
      dsimp only [W,B,A]
      ring
    exact symm_factor_eq (a:=A e) (c:=C e) (b:=B e) hs hxy hη.ne' rfl rfl hw


end
end Tok9
