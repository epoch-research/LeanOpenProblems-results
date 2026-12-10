import Submission.RadiusSwap

/-! # Irreducible factors in the two-branch projection -/
noncomputable section
open Polynomial
namespace Erdos104.RadiusPair

/-- A pair of conjugate, nonassociate irreducibles has irreducible product over the
fixed coefficient field if their product (up to a scalar) descends there. -/
lemma irred_of_twins {K L : Type*} [Field K] [Field L] (i : K→+*L) (θ : L ≃+* L)
    (hi : θ.toRingHom.comp i=i) (hs : θ.toRingHom.comp θ.toRingHom = RingHom.id L)
    (g : K[X]) (q : L[X]) (hq : Irreducible q) (hq2 : q.natDegree=2)
    (hqq : ¬ Associated q (q.map θ.toRingHom)) (hg : Associated (g.map i) (q*q.map θ.toRingHom)) :
    Irreducible g := by
  let q' := q.map θ.toRingHom
  have Hq' : Irreducible q' := (MulEquiv.irreducible_iff (Polynomial.mapEquiv θ)).mpr hq
  have hn := hq.ne_zero; have hn' := Hq'.ne_zero
  have Hq2' : q'.natDegree = 2 := by dsimp only [q']; rw [natDegree_map,hq2]
  have hg0 : g≠0 := by
    intro e; obtain ⟨u,hu⟩ := hg; apply mul_ne_zero hn hn'
    simpa only [e,Polynomial.map_zero,zero_mul] using hu.symm
  have hg4 : g.natDegree = 4 := by
    have he := (natDegree_le_of_dvd hg.dvd (mul_ne_zero hn hn')).antisymm (natDegree_le_of_dvd hg.dvd' ((Polynomial.map_ne_zero_iff i.injective).mpr hg0))
    simpa only [q',natDegree_map,natDegree_mul hn hn',hq2] using he
  apply (irreducible_iff_lt_natDegree_lt hg0 (fun hu => by rw [natDegree_eq_zero_of_isUnit hu] at hg4; contradiction)).mpr
  intro f hf hlen hd
  have hfg := (map_dvd i hd).trans hg.dvd
  have hf0 : f.map i ≠ 0 := (Polynomial.map_ne_zero_iff i.injective).mpr hf.ne_zero
  rw [hg4, Finset.mem_Ioc] at hlen
  have hFu : ¬IsUnit (f.map i) := by intro h; have he := natDegree_eq_zero_of_isUnit h; rw [natDegree_map] at he; omega
  obtain ⟨d,hdir,hdf⟩ := WfDvdMonoid.exists_irreducible_factor hFu hf0
  have flip : q ∣ f.map i ↔ q' ∣ f.map i := by
    constructor
    · intro h; simpa only [q',map_map,hi] using map_dvd θ.toRingHom h
    · intro h; simpa only [q',map_map,hi,hs,Polynomial.map_id] using map_dvd θ.toRingHom h
  have hqf : q ∣ f.map i := by
    rcases hdir.prime.dvd_or_dvd (hdf.trans hfg) with h|h
    · exact (hdir.associated_of_dvd hq h).dvd'.trans hdf
    · exact flip.mpr ((hdir.associated_of_dvd Hq' h).dvd'.trans hdf)
  have hc : IsRelPrime q q' := hq.isRelPrime_iff_not_dvd.mpr (fun d => hqq (hq.associated_of_dvd Hq' d))
  have he := natDegree_le_of_dvd (hc.mul_dvd hqf (flip.mp hqf)) hf0
  rw [natDegree_mul hn hn',hq2,Hq2',natDegree_map] at he; omega

namespace Site
variable (s q : Site)

abbrev θ : s.Ext ≃+* s.Ext := starRingAut
@[simp] lemma θ_j (x:Tfield) : s.θ.toRingHom (s.j x)=s.j x := by change star _ = _; simp [QuadraticAlgebra.algebraMap_eq]
lemma θ_t_ne : s.θ.toRingHom s.t ≠ s.t := by
  intro h; have he := congrArg QuadraticAlgebra.im h
  change (star s.t).im = s.t.im at he; rw [QuadraticAlgebra.im_star] at he
  exact s.t_im (by linear_combination -he/2)

lemma nonsq_after_swap (hR : s.R=q.R) (hpq : delta s.R s.p s.P q.p ≠ 0) (v:s.Ext) :
    v^2 ≠ s.φ q.d := by
  have he : ∀u:Tfield, u^2 ≠ s.d*q.d := by
    rw [s.d_eq,q.d_eq,← map_mul,hR]; rw [hR] at hpq
    exact prod_nonsquare q.nzp q.off hpq
  have hh : ∀w:s.Ext, w^2≠s.j q.d := s.no_sq_over_ext q.d q.d_nonsq he
  intro e; apply hh (s.swap v)
  have := congrArg s.swap e
  simpa only [map_pow,d,map_delta,phi_C,phi_X,swap_j,swap_t] using this

def branch := poly (s.j (kC q.R)) (s.j (kC q.p)) (s.j (kC q.P)) s.t

lemma branch_deg : (s.branch q).natDegree=2 := by
  apply natDegree_quadratic
  have := (map_ne_zero_iff _ s.φ.injective).mpr q.a_ne
  simpa only [a,map_A,phi_C,phi_X] using this

lemma branch_ir (hR : s.R=q.R) (hpq : delta s.R s.p s.P q.p ≠ 0) : Irreducible (s.branch q) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [branch_deg]; decide
  · intro x hx
    have H : s.φ q.a*x^2+s.φ q.b*x+s.φ q.c=0 := by
      simpa only [a,b,c,phi_C,phi_X,map_A,map_B,map_C₀,branch,poly_eval,F,IsRoot.def] using hx
    have D := congrArg s.φ q.discr; simp only [map_sub,map_mul,map_pow,map_ofNat] at D
    have Hsc : s.φ q.sc ≠0 := (map_ne_zero_iff _ s.φ.injective).mpr q.sc_ne
    apply s.nonsq_after_swap q hR hpq ((2*s.φ q.a*x+s.φ q.b)/s.φ q.sc)
    rw [div_pow,div_eq_iff (pow_ne_zero _ Hsc)]; linear_combination D+4*s.φ q.a*H

lemma branch_not_associated (hq : q.p*q.P+q.R ≠ 2) : ¬Associated (s.branch q) ((s.branch q).map s.θ.toRingHom) := by
  unfold branch; rw [map_poly,θ_j,θ_j,θ_j]
  rintro ⟨u,hu⟩
  let c := (u:s.Ext[X]).coeff 0
  have he : (u:s.Ext[X])=C c := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u.isUnit)
  rw [he,mul_comm] at hu
  have coeffs (a b c t : s.Ext) : ∀k:Fin 3, (poly a b c t).coeff k.val = ![C₀ a b c t,B a b c t,A a b c t] k := by
    intro k; fin_cases k <;> simp [poly,coeff_X_pow,coeff_X,coeff_C,-map_A,-map_B,-map_C₀]
  have H (k:Fin 3) := congrArg (fun P : s.Ext[X] => P.coeff k.val) hu
  simp only [coeff_C_mul,coeffs] at H
  let f := s.j.comp (algebraMap ℂ Tfield)
  have Hsq : f q.p*f q.P+f q.R ≠ 2 := by simpa only [map_mul,map_add,map_ofNat] using f.injective.ne hq
  have Hoff : f q.p*f q.P ≠ f q.R := by rw [← map_mul]; exact (f.injective.ne q.off)
  apply s.θ_t_ne
  exact recover ((map_ne_zero_iff _ f.injective).mpr q.nzR) Hoff Hsq (H 0).symm (H 1).symm (H 2).symm

end Site
end Erdos104.RadiusPair
