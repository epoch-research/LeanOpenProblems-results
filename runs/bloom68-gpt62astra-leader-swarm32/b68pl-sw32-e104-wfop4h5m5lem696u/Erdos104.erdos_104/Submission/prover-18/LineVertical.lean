import Submission.LineEncode

/-! # Same-projection chord pairs

The vertical case has a quadratic reduced equation. The pair of height squares is
recovered (unordered) by the two Möbius pole/constant invariants.
-/
noncomputable section
open Polynomial
namespace Erdos104.LineQuartic

variable {F : Type*} [Field F]

/-- Auxiliary monic-and-affine quadratics for composing two sites on the same vertical. -/
def base (u : F) := (X-C u)^2

def Ma (v w : F) := v^2*(1-4/(v^2-w^2))
def Mb (v w : F) := w^2*(1+4/(v^2-w^2))
def Mc (v w : F) := v^2*w^2

def Na (u v w : F) := base u + C (Ma v w)
def Nb (u v w : F) := C (Mb v w)*base u + C (Mc v w)

def L (u v w : F) : F[X][X] := taylor (-C u) (C (Na u v w)*X^2+C (Nb u v w))

def LL (u v w : ℝ) := (L (u:ℂ) v w).map (algebraMap ℂ[X] (RatFunc ℂ))

lemma eval_L (u v w x y : F) : ((L u v w).eval (C y)).eval x =
    ((x-u)^2+Ma v w)*(y-u)^2 + Mb v w*(x-u)^2+ Mc v w := by
  simp [L,Na,Nb,base,← sub_eq_add_neg]; ring

lemma L_zero_of_match (u v w x z y : F) (hne : v^2≠w^2)
    (hp : (((x-u)^2+v^2)*((z-u)^2+v^2)) = 4*v^2)
    (hq : (((z-u)^2+w^2)*((y-u)^2+w^2)) = 4*w^2) : ((L u v w).eval (C y)).eval x = 0 := by
  rw [eval_L,Ma,Mb,Mc]
  field_simp [sub_ne_zero.mpr hne]
  linear_combination ((y-u)^2+w^2)*hp - ((x-u)^2+v^2)*hq

private lemma quadratic_irred {a b : F} (ha : a ≠ 0) (h : ∀ t : F, t^2 ≠ -a*b) :
    Irreducible (C a *X^2+C b) := by
  let p := C a*X^2+C b
  have hp : p.natDegree=2 := by unfold p; compute_degree!
  have hp0 : p ≠ 0 := by intro e; simp [e] at hp
  have hpu : ¬ IsUnit p := by intro hu; rw [natDegree_eq_zero_of_isUnit hu] at hp; omega
  apply (irreducible_iff_lt_natDegree_lt hp0 hpu).mpr
  intro q _ hq hd
  rw [Finset.mem_Ioc,hp] at hq
  obtain ⟨c,hc,d,e⟩ := natDegree_eq_one.mp (show q.natDegree=1 by omega)
  have : p.eval (-d/c) = 0 := by obtain ⟨k,hk⟩ := hd; rw [hk,← e]; simp; left; field_simp; ring
  apply h (a*(-d/c))
  simp [p] at this
  linear_combination a*this

private lemma det_nonzero {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) (hd : v^2 ≠ w^2) :
    Ma v w * Mb v w - Mc v w ≠ 0 := by
  intro h
  have hd := sub_ne_zero.mpr hd
  simp [Ma,Mb,Mc] at h
  field_simp [hd] at h
  apply (mul_ne_zero (pow_ne_zero 2 hv) (pow_ne_zero 2 hw))
  linear_combination -h/16

private lemma proper_lead {u v w : ℝ} (hv : 0 < v) (hw : v < w) :
    ∃ z : ℂ, (Na (u:ℂ) v w).eval z=0 ∧ (Na (u:ℂ) v w).derivative.eval z ≠ 0 ∧
      (Nb (u:ℂ) v w).eval z ≠ 0 := by
  have hnd : 0 < -(v^2-w^2) := by nlinarith
  have hMa : Ma v w ≠ 0 := by
    have h : 4/(v^2-w^2) < 0 := div_neg_of_pos_of_neg (by norm_num) (neg_pos.mp hnd)
    exact mul_ne_zero (pow_ne_zero 2 hv.ne') (by linarith)
  have hMa' : Ma (v:ℂ) w ≠ 0 := by dsimp [Ma] at *; exact_mod_cast hMa
  have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hw' : (w:ℂ) ≠ 0 := by exact_mod_cast (hv.trans hw).ne'
  have hd : (v:ℂ)^2 ≠ (w:ℂ)^2 := by exact_mod_cast sub_ne_zero.mp (neg_pos.mp hnd).ne
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-Ma (v:ℂ) w) (n:=2) (by decide)
  have ht0 : t ≠ 0 := by intro e; rw [e] at ht; simp_all
  refine ⟨(u:ℂ)+t, ?_, ?_, ?_⟩
  · simp [Na,base,ht]
  · simp [Na,base,derivative_pow,ht0]
  · simp [Nb,base,ht]
    intro h; apply det_nonzero hv' hw' hd; linear_combination -h

lemma irred_L {u v w : ℝ} (hv : 0 < v) (hw : v < w) : Irreducible (LL u v w) := by
  let i := algebraMap ℂ[X] (RatFunc ℂ)
  obtain ⟨z,hz,ha,hb⟩ := proper_lead (u:=u) hv hw
  have ha' : Na (u:ℂ) v w ≠ 0 := by intro e; simp [e] at ha
  unfold LL L
  rw [map_taylor]
  apply (MulEquiv.irreducible_iff (taylorEquiv (i (-C (u:ℂ))))).mpr
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
  apply quadratic_irred ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr ha')
  have h1 : (-Na (u:ℂ) v w*Nb (u:ℂ) v w).eval z=0 := by simp [hz]
  have h2 : (derivative (-Na (u:ℂ) v w*Nb (u:ℂ) v w)).eval z ≠ 0 := by
    simpa [derivative_mul,hz] using mul_ne_zero ha hb
  simpa using not_sq_of_simple z h1 h2

private lemma assoc_quad [CharZero F] {a c a' c' s t : F} (ha : a ≠ 0)
    (h : Associated (taylor s (C a*X^2+C c)) (taylor t (C a'*X^2+C c'))) :
    s=t ∧ a*c'=a'*c := by
  obtain ⟨U,h⟩ := h
  let r := (U : F[X]).coeff 0
  have hu : (U:F[X])=C r := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit U.isUnit)
  have hr : r ≠ 0 := by intro e; apply U.ne_zero; rw [hu,e,map_zero]
  rw [hu] at h
  have hh := congrArg (taylor (-t)) h
  simp only [taylor_mul,taylor_C,taylor_taylor,neg_add_cancel,taylor_zero] at hh
  have h1 := congrArg (fun p : F[X] => p.coeff 1) hh
  generalize hk : -t+s=k at h1
  simp only [coeff_mul_C,map_add,taylor_mul,taylor_C,taylor_X_pow,
    coeff_add,coeff_C_mul,coeff_X_add_C_pow,coeff_C,coeff_X_pow] at h1
  norm_num [Nat.choose,ha,hr] at h1
  have hst : s=t := by linear_combination hk+h1
  subst t
  rw [neg_add_cancel,taylor_zero] at hh
  have h2 : a*r=a' := by simpa [coeff_mul_C,coeff_X_pow] using congrArg (fun p : F[X] => p.coeff 2) hh
  have h0 : c*r=c' := by simpa [coeff_mul_C,coeff_X_pow] using congrArg (fun p : F[X] => p.coeff 0) hh
  exact ⟨rfl,by rw [← h2,← h0]; ring⟩

lemma params_of_associated_vertical {u v w U V W : ℝ} (hv : 0<v) (hw : v<w)
    (hV : 0 < V) (hW : V < W) (h : Associated (LL u v w) (LL U V W)) : u=U ∧ v=V ∧ w=W := by
  let i := algebraMap ℂ[X] (RatFunc ℂ)
  obtain ⟨z,_,haz,_⟩ := proper_lead (u:=u) hv hw
  have ha : i (Na (u:ℂ) v w) ≠ 0 := by
    apply (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr
    intro e; simp [e] at haz
  unfold LL L at h
  rw [map_taylor,map_taylor] at h
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C] at h
  obtain ⟨hu,hAB⟩ := assoc_quad ha h
  replace hu := RatFunc.algebraMap_injective ℂ hu
  replace hu : u=U := by simpa using hu
  subst U
  have hh : Na (u:ℂ) v w * Nb (u:ℂ) V W = Na (u:ℂ) V W * Nb (u:ℂ) v w := by
    apply RatFunc.algebraMap_injective ℂ; simpa only [map_mul] using hAB
  replace hh := congrArg (taylor (u:ℂ)) hh
  simp [Na,Nb,base,taylor_pow] at hh
  let a := Ma (v:ℂ) w; let b := Mb (v:ℂ) w; let c := Mc (v:ℂ) w
  let A := Ma (V:ℂ) W; let B := Mb (V:ℂ) W; let d := Mc (V:ℂ) W
  change (X^2+C a)*(C B*X^2+C d) = (X^2+C A)*(C b*X^2+C c) at hh
  have expan (x y z : ℂ) : (X^2+C x)*(C y*X^2+C z) = C y*X^4 + C (z+x*y)*X^2 + C (x*z) := by
    simp only [map_add,map_mul]; ring
  rw [expan,expan] at hh
  have h4 : B=b := by simpa [coeff_X_pow,-map_add,-map_mul,coeff_C_mul] using congrArg (fun P:ℂ[X] => P.coeff 4) hh
  have h2 : d+a*B=c+A*b := by simpa [coeff_X_pow,-map_add,-map_mul,coeff_C_mul] using congrArg (fun P:ℂ[X] => P.coeff 2) hh
  have h0 : a*d=A*c := by simpa [coeff_X_pow,-map_add,-map_mul,coeff_C_mul] using congrArg (fun P:ℂ[X] => P.coeff 0) hh
  rw [h4] at h2
  have hn : v^2 ≠ w^2 := by nlinarith
  have hN : V^2 ≠ W^2 := by nlinarith
  have hdet : a*b-c ≠ 0 := det_nonzero (by exact_mod_cast hv.ne') (by exact_mod_cast (hv.trans hw).ne') (by exact_mod_cast hn)
  have hA : a=A := by
    apply sub_eq_zero.mp; apply (mul_eq_zero.mp ?_).resolve_right hdet
    linear_combination a*h2-h0
  rw [hA] at h2
  replace h2 : d=c := add_right_cancel h2
  have hsum (x y : ℂ) (hf : x^2≠y^2) : Ma x y + Mb x y = x^2+y^2-4 := by
    rw [Ma,Mb]; field_simp [sub_ne_zero.mpr hf]; ring
  have hs : (V:ℂ)^2+W^2=(v:ℂ)^2+w^2 := by
    have hL : a+b=(v:ℂ)^2+w^2-4 := hsum (v:ℂ) w (by exact_mod_cast hn)
    have hR : A+B=(V:ℂ)^2+W^2-4 := hsum (V:ℂ) W (by exact_mod_cast hN)
    linear_combination hL-hR+h4-hA
  replace hs : V^2+W^2=v^2+w^2 := by exact_mod_cast hs
  replace h2 : V^2*W^2=v^2*w^2 := by dsimp [d,c,Mc] at h2; exact_mod_cast h2
  have hroot : (V^2-v^2)*(V^2-w^2)=0 := by linear_combination V^2*hs-h2
  rcases mul_eq_zero.mp hroot with hvv|hvw
  · exact ⟨rfl,by nlinarith, by nlinarith⟩
  · exfalso; nlinarith

end Erdos104.LineQuartic
