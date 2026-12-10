import FormalConjecturesUtil

/-! # Irreducible even quartics and the chord-pair correspondence on a line -/
noncomputable section
open Polynomial
namespace Erdos104.LineQuartic

variable {K : Type*} [Field K]

/-- A homogeneous coefficient test sufficient for irreducibility of an even quartic. -/
lemma irreducible_even {a b c : K} (ha : a ≠ 0)
    (hd : ∀ x : K, x^2 ≠ b^2 - 4*a*c) (hc : ∀ x : K, x^2 ≠ a*c) :
    Irreducible (C a * X^4 + C b * X^2 + C c) := by
  let p := C a * X^4 + C b * X^2 + C c
  change Irreducible p
  have hp4 : p.natDegree = 4 := by unfold p; compute_degree!
  have hp0 : p ≠ 0 := by intro e; simp [e] at hp4
  have hpu : ¬ IsUnit p := by intro hu; rw [Polynomial.natDegree_eq_zero_of_isUnit hu] at hp4; omega
  apply (Polynomial.irreducible_iff_lt_natDegree_lt hp0 hpu).mpr
  intro q hq hdeg hdvd
  rw [hp4, Finset.mem_Ioc] at hdeg
  rcases show q.natDegree=1 ∨ q.natDegree=2 by omega with h1|h2
  · obtain ⟨A, hA, B, h⟩ := Polynomial.natDegree_eq_one.mp h1
    have he : p.eval (-B/A)=0 := by
      obtain ⟨s,hs⟩ := hdvd
      rw [hs, ← h]
      simp; left; field_simp; ring
    simp [p] at he
    let r := -B/A
    change a*r^4 + b*r^2 + c = 0 at he
    apply hd (2*a*r^2+b)
    linear_combination 4*a*he
  · obtain ⟨s,hs⟩ := hdvd
    have hs0 : s ≠ 0 := by rintro rfl; simp_all
    have hs2 : s.natDegree = 2 := by
      rw [hs,natDegree_mul hq.ne_zero hs0,h2] at hp4
      omega
    let v := q.coeff 0
    let u := q.coeff 1
    let z := s.coeff 0
    let t := s.coeff 1
    have H0 := congrArg (fun P : K[X] => P.coeff 0) hs
    have H1 := congrArg (fun P : K[X] => P.coeff 1) hs
    have H2 := congrArg (fun P : K[X] => P.coeff 2) hs
    have H3 := congrArg (fun P : K[X] => P.coeff 3) hs
    have H4 := congrArg leadingCoeff hs
    have Hq : q.coeff 2 = 1 := h2 ▸ hq.coeff_natDegree
    have Hs : s.coeff 2 = a := by
      rw [leadingCoeff_mul,hq,one_mul] at H4
      have Hp : p.leadingCoeff = a := by rw [← coeff_natDegree,hp4]; simp [p,coeff_X_pow]
      rw [← hs2,coeff_natDegree,← H4,Hp]
    simp only [p,coeff_add,coeff_X_pow,coeff_C,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at H0 H1 H2 H3
    norm_num [Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt (show q.natDegree<3 by omega),
      coeff_eq_zero_of_natDegree_lt (show s.natDegree<3 by omega), Hq,Hs] at H0 H1 H2 H3
    change c = v*z at H0
    change 0 = v*t + u*z at H1
    change b = v*a + u*t + z at H2
    change 0 = u*a + t at H3
    have hchoice : u*(z-v*a)=0 := by linear_combination -H1 + v*H3
    rcases mul_eq_zero.mp hchoice with h | h
    · have h' : t=0 := by rw [h] at H3; simpa using H3.symm
      apply hd (v*a-z)
      rw [H2,H0,h,h']; ring
    · have h' : z=v*a := sub_eq_zero.mp h
      apply hc (v*a)
      rw [H0,h']; ring

/-- A polynomial with a simple root is not a square even over the rational function field. -/
lemma not_sq_of_simple {f : K[X]} (z : K) (hz : f.eval z = 0) (hd : f.derivative.eval z ≠ 0)
    (r : RatFunc K) : r^2 ≠ algebraMap K[X] (RatFunc K) f := by
  intro hr
  obtain ⟨g, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R:=K[X])
    (x:=r) (n:=2) (by decide) (hr ▸ isIntegral_algebraMap)
  rw [← map_pow] at hr
  replace hr := RatFunc.algebraMap_injective K hr
  subst f
  simp only [eval_pow, sq_eq_zero_iff] at hz
  apply hd
  simp [derivative_pow,hz]

lemma nonsquare_scaled {F : Type*} [Field F] {d k : F} (hd : ∀ r : F, r^2 ≠ d) (hk : k ≠ 0) :
    ∀ r : F, r^2 ≠ k^2*d := by
  intro r hr
  apply hd (r/k)
  rw [div_pow,hr]; field_simp

/-- Quadratic distance to a point with data `u,v` in complex isotropic algebra. -/
def A (u v : K) : K[X] := (X - C u)^2 + C (v^2)

/-- Polynomial coefficients before the translation in the final variable. -/
def f (u v w : K) : K[X] := C (4*w^2)*A u v

def e (u v s w : K) : K[X] := C (v^2-w^2-(s-u)^2)*A u v - C (4*v^2)

def b (u v s : K) : K[X] := C (4*(s-u)^2*v^2)*(C 4 - A u v)*A u v

/-- Coefficient of T², for T=(y−s)². -/
def E₂ (u v s w : K) := e u v s w ^ 2 - b u v s

def E₁ (u v s w : K) := 2 * e u v s w * f u v w + (C (2*w^2)) * E₂ u v s w

def E₀ (u v s w : K) := f u v w ^ 2 + C (2*w^2) * f u v w * e u v s w + C (w^4)*E₂ u v s w

def core (u v s w : K) : K[X][X] := C (E₂ u v s w)*X^4 + C (E₁ u v s w)*X^2 + C (E₀ u v s w)

/-- Composition eliminant in unshifted `(x,y)` coordinates. -/
def H (u v s w : K) : K[X][X] := (taylorEquiv (-C s)) (core u v s w)

/-- The tensor-product formula behind composing the two chord-pair correspondences. -/
lemma eval_H (u v s w x y : K) :
    ((H u v s w).eval (C y)).eval x =
      (4*w^2*((x-u)^2+v^2) -4*v^2*((y-s)^2+w^2)+
        (v^2-w^2-(s-u)^2)*((x-u)^2+v^2)*((y-s)^2+w^2))^2 -
      4*(s-u)^2*v^2*(4-((x-u)^2+v^2))*((x-u)^2+v^2)*((y-s)^2+w^2)^2 := by
  change ((Polynomial.taylor (-C s) (core u v s w)).eval (C y)).eval x = _
  rw [Polynomial.taylor_eval]
  simp [core,E₀,E₁,E₂,f,e,b,A, ← sub_eq_add_neg]
  rw [show w^4=(w^2)^2 by ring, show (y-s)^4=((y-s)^2)^2 by ring]
  generalize (x - u) ^ 2 + v ^ 2 = av
  generalize (y - s) ^ 2 = ys
  generalize s-u = d
  generalize v ^ 2 = vv
  generalize w ^ 2 = ww
  ring

/-- Eliminating the intermediate real coordinate. This identity is valid over any field. -/
lemma H_zero_of_match (u v s w x z y : K)
    (hp : (((x-u)^2+v^2)*((z-u)^2+v^2)) = 4*v^2)
    (hq : (((z-s)^2+w^2)*((y-s)^2+w^2)) = 4*w^2) : ((H u v s w).eval (C y)).eval x = 0 := by
  rw [eval_H]
  let a := (x-u)^2+v^2
  let B := (y-s)^2+w^2
  let L := 4*w^2*a-4*v^2*B+(v^2-w^2-(s-u)^2)*a*B
  change L^2-4*(s-u)^2*v^2*(4-a)*a*B^2=0
  have hl : L = -2*(s-u)*(z-u)*a*B := by
    change a*((z-u)^2+v^2)=4*v^2 at hp
    change ((z-s)^2+w^2)*B=4*w^2 at hq
    dsimp only [L]; linear_combination B * hp - a*hq
  rw [hl]
  change a*((z-u)^2+v^2)=4*v^2 at hp
  linear_combination 4*(s-u)^2*a*B^2*hp

lemma disc_factor (u v s w : K) :
    E₁ u v s w ^ 2 - 4*E₂ u v s w*E₀ u v s w =
       (C (4*(s-u)*v)*f u v w)^2 * ((C 4 - A u v)*A u v) := by
  simp only [E₁,E₀,E₂, f,b, map_pow,map_mul,map_sub, map_ofNat]
  ring

/-- The first branch obstruction, at x=u+iv. -/
lemma disc_not_sq (u v s w : ℝ) (hd : s ≠ u) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∀ r : RatFunc ℂ, r^2 ≠ algebraMap ℂ[X] (RatFunc ℂ)
      (E₁ (u:ℂ) v s w^2 - 4 * E₂ (u:ℂ) v s w * E₀ (u:ℂ) v s w) := by
  let i := algebraMap ℂ[X] (RatFunc ℂ)
  let z : ℂ := u+v*Complex.I
  have ha : (A (u:ℂ) v).eval z=0 := by simp [A,z, mul_pow,Complex.I_sq]
  have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv
  have hw' : (w:ℂ) ≠ 0 := by exact_mod_cast hw
  have hd' : (s:ℂ) - u ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hd
  have hA : A (u:ℂ) v ≠ 0 := by
    have h : (A (u:ℂ) v).natDegree=2 := by unfold A; compute_degree!
    intro e; simp [e] at h
  have hF : f (u:ℂ) v w ≠ 0 := by unfold f; exact mul_ne_zero (Polynomial.C_ne_zero.mpr (by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hw'))) hA
  rw [disc_factor, map_mul, map_pow]
  apply nonsquare_scaled
  · apply not_sq_of_simple z
    · simp [ha]
    · simp [derivative_mul,A,derivative_pow,z,mul_pow,Complex.I_sq,hv',Complex.I_ne_zero]
  · apply (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr
    exact mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hd') hv')) hF

/-- The two factors of the leading coefficient arise from the poles of the second site. -/
def fac (u v : K) (l : K) : K[X] := C l * A u v - C (4*v^2)

def ell (u v s w : ℂ) : ℂ := (s-u)^2 + v^2 - w^2 + 2*(s-u)*w*Complex.I

lemma factor_E₂ (u v s w : ℂ) : E₂ u v s w =
    fac u v (ell u v s w) * fac u v (ell u v s (-w)) := by
  simp only [E₂,e,b,fac,ell,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
  have h: (C Complex.I : ℂ[X])^2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  linear_combination 4 * (C s - C u)^2*(C w)^2*(A u v)^2*h

/-- A simple zero of the first factor of `E₂` can always be chosen outside `E₀`.
Realness of the sites is used precisely to separate the levels by imaginary parts. -/
lemma lead_times_const_simple (u v s w : ℝ) (hd : s ≠ u) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ ξ : ℂ, (E₂ (u:ℂ) v s w * E₀ (u:ℂ) v s w).eval ξ = 0 ∧
      ((E₂ (u:ℂ) v s w * E₀ (u:ℂ) v s w).derivative.eval ξ) ≠ 0 := by
  let l := ell (u:ℂ) v s w
  let l' := ell (u:ℂ) v s (-w)
  let d : ℂ := (s:ℂ) - u
  have hdr := sub_ne_zero.mpr hd
  have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv
  have hw' : (w:ℂ) ≠ 0 := by exact_mod_cast hw
  have hi : l.im = 2*(s-u)*w := by
    simp [l,ell,pow_two,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.mul_re]
  have hi' : l'.im = -(2*(s-u)*w) := by
    simp [l',ell,pow_two,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.mul_re]
  have hne : (2*(s-u)*w) ≠ 0 := by positivity
  have hl : l ≠ 0 := fun h => hne (hi.symm.trans (by simp [h]))
  have hl4 : l ≠ 4 := fun h => hne (hi.symm.trans (by simp [h]))
  have hll : l' ≠ l := by intro h; rw [h,hi] at hi'; exact hne (by linarith)
  have h1 : (1 - d^2 - d*(w:ℂ)*Complex.I) ≠ 0 := by
    intro h
    apply (mul_ne_zero hdr hw)
    have h' := congrArg Complex.im h
    simpa [d, pow_two, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re] using h'
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (4*(v:ℂ)^2/l-(v:ℂ)^2) (n:=2) (by decide)
  let ξ := (u:ℂ)+t
  have ht0 : t ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2≠0)] at ht
    have he : 4*(v:ℂ)^2/l=(v:ℂ)^2 := by linear_combination -ht
    rw [div_eq_iff hl] at he
    exact hl4 (mul_right_cancel₀ (pow_ne_zero 2 hv') (by linear_combination -he))
  let a := (A (u:ℂ) v).eval ξ
  have ha : a=4*(v:ℂ)^2/l := by simp [a,A,ξ,ht]
  have ha0 : a ≠ 0 := by rw [ha]; exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hv')) hl
  have hal : l*a=4*(v:ℂ)^2 := by rw [ha]; field_simp
  have hz : (fac (u:ℂ) v l).eval ξ = 0 := by
    simp only [fac,eval_sub,eval_mul,eval_C,sub_eq_zero]; exact hal
  have hz' : (fac (u:ℂ) v l').eval ξ ≠ 0 := by
    simp only [fac,eval_sub,eval_mul,eval_C, sub_ne_zero]
    change l'*a ≠ 4*(v:ℂ)^2; rw [← hal]
    exact fun h => hll (mul_right_cancel₀ ha0 h)
  have hzD : (fac (u:ℂ) v l).derivative.eval ξ ≠ 0 := by
    simp [fac,A,ξ,derivative_mul,derivative_pow,ht0,hl]
  have hE₂ : (E₂ (u:ℂ) v s w).eval ξ = 0 := by
    rw [factor_E₂,eval_mul]; change _ * (fac (u:ℂ) v l').eval ξ = _; rw [hz,zero_mul]
  have hE₂' : (E₂ (u:ℂ) v s w).derivative.eval ξ ≠ 0 := by
    rw [factor_E₂,derivative_mul,eval_add,eval_mul,eval_mul]
    change (fac (u:ℂ) v l).derivative.eval ξ * (fac (u:ℂ) v l').eval ξ +
      (fac (u:ℂ) v l).eval ξ * (fac (u:ℂ) v l').derivative.eval ξ ≠ 0
    simpa [hz] using mul_ne_zero hzD hz'
  have he : (e (u:ℂ) v s w).eval ξ = -2*d*(d+(w:ℂ)*Complex.I)*a := by
    simp only [e,eval_sub,eval_mul,eval_C]
    change ((v:ℂ)^2-(w:ℂ)^2-d^2)*a - _ = _
    rw [← hal]; unfold l ell d; ring
  have hf : (f (u:ℂ) v w).eval ξ = 4*(w:ℂ)^2*a := by simp [f,a]
  have hE₀ : (E₀ (u:ℂ) v s w).eval ξ ≠ 0 := by
    have h : (4*(w:ℂ)^2*a)^2 * (1-d^2-d*w*Complex.I) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hw')) ha0)) h1
    convert h using 1
    simp [E₀,he,hf,hE₂]; ring
  exact ⟨ξ, by simp [hE₂], by simpa [derivative_mul,hE₂] using mul_ne_zero hE₂' hE₀⟩

/-- The proper two-site elimination quartic is irreducible in y over ℂ(x). -/
lemma irred_H (u v s w : ℝ) (hd : s ≠ u) (hv : v ≠ 0) (hw : w ≠ 0) :
    Irreducible ((H (u:ℂ) v s w).map (algebraMap ℂ[X] (RatFunc ℂ))) := by
  let i := algebraMap ℂ[X] (RatFunc ℂ)
  obtain ⟨ξ,hξ,hξ'⟩ := lead_times_const_simple u v s w hd hv hw
  have hcore : Irreducible ((core (u:ℂ) v s w).map i) := by
    simp only [core,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
    apply irreducible_even
    · apply (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr
      intro h; simp [h] at hξ'
    · simpa only [map_sub,map_mul,map_pow,map_ofNat] using disc_not_sq u v s w hd hv hw
    · simpa only [map_mul] using not_sq_of_simple ξ hξ hξ'
  change Irreducible ((Polynomial.taylor _ (core (u:ℂ) v s w)).map i)
  rw [map_taylor]
  exact (MulEquiv.irreducible_iff (taylorEquiv (i (-C (s:ℂ))))).mpr hcore

end Erdos104.LineQuartic
