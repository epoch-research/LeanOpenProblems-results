import Submission.RadiusProjection

/-! # Uniform parameter recovery for the projected radius quartic -/
noncomputable section
open Polynomial
namespace Erdos104.RadiusPair

section specialization
variable {K : Type*} [Field K] {G H : K[X][X]}
private abbrev πr := algebraMap K[X] (RatFunc K)

/-- Proportional over K(x) means pointwise proportional at every pair of nonzero fibers,
even when leading coefficients vanish. -/
lemma cross_coeff (h : Associated (G.map πr) (H.map πr)) (j k : ℕ) :
    G.coeff j * H.coeff k = H.coeff j * G.coeff k := by
  obtain ⟨u,hh⟩ := h
  rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u.isUnit)] at hh
  have eqcoef (k : ℕ) : πr (G.coeff k) * (u:(RatFunc K)[X]).coeff 0 = πr (H.coeff k) := by
    simpa only [coeff_mul_C,coeff_map] using congrArg (fun p:(RatFunc K)[X] => p.coeff k) hh
  apply RatFunc.algebraMap_injective K
  change πr _ = πr _
  rw [map_mul,map_mul,← eqcoef,← eqcoef]; ring

def fiber (G : K[X][X]) (x : K) := G.map (evalRingHom x)
lemma fiber_cross (h : Associated (G.map πr) (H.map πr)) (x : K) (j : ℕ) :
    C ((fiber G x).coeff j) * fiber H x = C ((fiber H x).coeff j) * fiber G x := by
  ext k; simpa only [fiber,coeff_C_mul,coeff_map,map_mul] using congrArg (evalRingHom x) (cross_coeff h j k)

lemma fiber_scalar (h : Associated (G.map πr) (H.map πr)) {x : K} (hg : fiber G x ≠ 0) (hh : fiber H x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ fiber G x = C c * fiber H x := by
  let j := (fiber H x).natDegree
  let c := (fiber H x).leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hh
  let b := (fiber G x).coeff j
  have hq : C b*fiber H x = C c*fiber G x := fiber_cross h x j
  have hb : b ≠ 0 := by
    intro e; rw [e,map_zero,zero_mul] at hq; exact mul_ne_zero (C_ne_zero.mpr hc) hg hq.symm
  refine ⟨b / c, div_ne_zero hb hc, ?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr hc); rw [← hq,← mul_assoc,← map_mul,mul_div_cancel₀ _ hc]

/-- The bad fiber locator. -/
def loc (G : K[X][X]) := G.leadingCoeff * G.resultant G.derivative

lemma loc_ne [CharZero K] (hi : Irreducible (G.map πr)) : loc G ≠ 0 := by
  have hg : G≠0 := by rintro rfl; simp at hi
  apply mul_ne_zero (leadingCoeff_ne_zero.mpr hg)
  intro hz
  have hr := resultant_ne_zero (G.map πr) (derivative (G.map πr)) hi.separable
  apply hr
  rw [derivative_map,natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K),natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K),resultant_map_map,hz,map_zero]

lemma loc_eval_of_square [CharZero K] {x : K} (h : Associated (G.map πr) (H.map πr)) (hG : 2<G.natDegree)
    {f : K[X]} {c : K} (hc:c≠0) (hf:f≠0) (hd:f.natDegree≤2) (hh : fiber H x = C c * f^2) : (loc G).eval x = 0 := by
  rw [loc,eval_mul,mul_eq_zero]; by_contra! hn
  let e := evalRingHom x
  have hL : e G.leadingCoeff ≠0 := hn.1
  have hR : e (G.resultant G.derivative) ≠0 := hn.2
  have hdg : (fiber G x).natDegree=G.natDegree := natDegree_map_of_leadingCoeff_ne_zero e hL
  have hx : fiber G x ≠0 := by intro h; rw [h,natDegree_zero] at hdg; omega
  obtain ⟨b,hb,he⟩ := fiber_scalar h hx (hh ▸ mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hf))
  have hsep : (fiber G x).Separable := by
    by_contra nsep
    have hr := resultant_eq_zero_iff.mpr ⟨Or.inl hx,nsep⟩
    change (G.map e).resultant (G.map e).derivative = 0 at hr
    rw [derivative_map,natDegree_map_of_leadingCoeff_ne_zero e hL] at hr
    have hh : (G.derivative.map e).natDegree=G.derivative.natDegree := by
      rw [← derivative_map,natDegree_derivative,natDegree_derivative]; congr 1
    rw [hh,resultant_map_map] at hr; exact hR hr
  have hdiv : fiber G x ∣ f^2 := by
    rw [he,hh,← mul_assoc,← map_mul]
    apply (isUnit_C.mpr ((isUnit_iff_ne_zero).mpr (mul_ne_zero hb hc))).mul_left_dvd.mpr (dvd_refl _)
  have hh' := natDegree_le_of_dvd ((hsep.squarefree.dvd_pow_iff_dvd (by decide : 2≠0)).mp hdiv) hf
  omega

end specialization

namespace Site
variable (s q : Site)

lemma flip_H : Bivariate.swap (s.H q) = q.H s := by
  let ρ := (Bivariate.swap (R:=ℂ)).toRingHom
  have hc z : ρ (C (C z))=C (C z) := Bivariate.swap_C_C z
  have hx : ρ (C X) = X := Bivariate.swap_X
  have hy : ρ X = C X := Bivariate.swap_Y
  change ρ ((poly _ _ _ _).resultant (poly _ _ _ _) 2 2) = _
  rw [← resultant_map_map,map_poly,map_poly,hc,hc,hc,hc,hc,hc,hx,hy,resultant_comm]
  norm_num; rfl

lemma swap_coeff {K:Type*} [CommRing K] (p:K[X][X]) (m n:ℕ) : ((Bivariate.swap p).coeff m).coeff n = (p.coeff n).coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q h H => simp only [map_add,coeff_add,h,H]
  | monomial j l =>
    induction l using Polynomial.induction_on' with
    | add p q h H => simpa only [map_add,coeff_add] using congrArg₂ HAdd.hAdd h H
    | monomial k u =>
      rw [Bivariate.swap_monomial_monomial]; simp [coeff_monomial]; split_ifs <;> simp_all [coeff_monomial]

lemma coeffdeg_H (k : ℕ) : ((s.H q).coeff k).natDegree ≤ 4 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro n hn
  rw [← swap_coeff,flip_H,coeff_eq_zero_of_natDegree_lt (p:=q.H s) (by rwa [q.deg_H]),coeff_zero]

private lemma poly_special : poly s.R s.p s.P s.p=C (-(s.p*s.P-s.R)^2)*X^2 := by
  simp only [poly,A_self,B,C₀,sub_self,mul_zero,zero_mul,add_zero,C_0]

lemma fiber_self : fiber (s.H q) s.p = C (-(s.p*s.P-s.R)^2)^2*(poly q.R q.p q.P 0)^2 := by
  change ((compAt _ _ _ _ _ _ _).map (evalRingHom s.p)) = _
  rw [map_compAt]; simp only [coe_evalRingHom,eval_C,eval_X]
  rw [compAt,← map_poly (C:ℂ→+*ℂ[X]),poly_special]
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,resultant_C_mul_left]
  let u := poly (C q.R) (C q.p) (C q.P) (X:ℂ[X])
  have hu : u.natDegree ≤ 2 := natDegree_quadratic_le ..
  rw [resultant_X_pow_left u 2 2 hu,coeff_zero_eq_eval_zero,← C_0,eval_poly_at_C]

lemma self_nonzero : poly q.R q.p q.P 0≠0 := by
  by_cases hR : q.R=1
  · intro he; have hg := congrArg (eval (2*q.p)) he
    rw [poly_eval,F_zero,hR] at hg; have hn : q.p*q.P-1≠0 := sub_ne_zero.mpr (hR ▸ q.off)
    simp [two_mul,q.nzp,hn] at hg
  intro he; have hg := congrArg (eval (0:ℂ)) he
  apply (mul_ne_zero (pow_ne_zero 2 q.nzR) (mul_ne_zero (neg_ne_zero.mpr q.nzp) (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hR)) q.nzp)))
  simpa only [poly_eval,F_zero,zero_sub,mul_zero,zero_add,eval_zero,mul_assoc] using hg

lemma fiber_root : (fiber (s.H q) s.p).IsRoot q.p := by simp only [IsRoot.def,fiber_self,eval_mul,eval_pow,poly_eval,F_zero,sub_self,mul_zero,zero_mul,zero_pow (by decide : 2≠0)]

lemma self_degree_le : (fiber (s.H q) s.p).natDegree≤4 := natDegree_map_le.trans (s.deg_H q).le

lemma self_fiber_ne : fiber (s.H q) s.p≠0 := by
  rw [fiber_self]; exact mul_ne_zero (pow_ne_zero _ (C_ne_zero.mpr (neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr s.off)))))
    (pow_ne_zero _ q.self_nonzero)

lemma locates {G : ℂ[X][X]} (h : Associated (G.map π₀) ((s.H q).map π₀)) (hdeg : 2<G.natDegree) : (loc G).eval s.p = 0 := by
  apply loc_eval_of_square h hdeg (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr s.off))))
    q.self_nonzero (natDegree_quadratic_le ..)
  rw [fiber_self,← map_pow]

end Site
end Erdos104.RadiusPair
