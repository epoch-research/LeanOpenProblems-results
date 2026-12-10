import Submission.RadiusNorm

/-! # The projected composition is an irreducible quartic -/
noncomputable section
open Polynomial
namespace Erdos104.RadiusPair

lemma eval_poly_at_C {S : Type*} [CommRing S] (r p P t : S) :
    (poly (C r) (C p) (C P) (X:S[X])).eval (C t)=poly r p P t := by
  rw [poly_eval,F_swap]; simp only [F,poly, ← map_A,← map_B,← map_C₀]

namespace Site
variable (s q : Site)

private lemma poly_split : poly (s.j (kC s.R)) (s.j (kC s.p)) (s.j (kC s.P)) (s.j t₀) =
    C (s.j s.a) * ((X - C s.t)*(X - C (s.θ.toRingHom s.t))) := by
  have ht : s.j s.a*s.t^2+s.j s.b*s.t+s.j s.c=0 := by simpa only [a,b,c,map_A,map_B,map_C₀,F] using s.t_hit
  have h1 : s.j s.a*(s.t+s.θ.toRingHom s.t)= -s.j s.b := by
    change _*(_+star s.t) = _; ext <;> simp [t,QuadraticAlgebra.algebraMap_eq] <;> field_simp [s.a_ne] <;> ring
  have h0 : s.j s.a*(s.t*s.θ.toRingHom s.t)=s.j s.c := by linear_combination s.t*h1-ht
  have c1 := congrArg (C : s.Ext →+* s.Ext[X]) h1
  have c0 := congrArg (C : s.Ext →+* s.Ext[X]) h0
  simp only [map_mul,map_add,map_neg] at c1 c0
  simp only [poly,← map_A,← map_B,← map_C₀]
  change C (s.j s.a)*X^2+C (s.j s.b)*X+C (s.j s.c) = _
  linear_combination X*c1-c0

/-- Composition at the given first coordinate `x` using a universal second coordinate. -/
def compAt {T : Type*} [CommRing T] (r p P u q Q x : T) : T[X] :=
  (poly (C r) (C p) (C P) (C x)).resultant (poly (C u) (C q) (C Q) X) 2 2

lemma map_compAt {S T : Type*} [CommRing S] [CommRing T] (f:S→+*T) (r p P u q Q x : S) :
    (compAt r p P u q Q x).map f=compAt (f r) (f p) (f P) (f u) (f q) (f Q) (f x) := by
  change (mapRingHom f) _ = _
  rw [compAt,← resultant_map_map,map_poly,map_poly]
  simp only [coe_mapRingHom]
  rw [map_C,map_C,map_C,map_C,map_C,map_C,map_C,map_X]; rfl

/-- Polynomial with abscissa in the inner coefficient ring. -/
def H := compAt (C s.R) (C s.p) (C s.P) (C q.R) (C q.p) (C q.P) X
abbrev π₀ := algebraMap ℂ[X] Tfield

lemma proj_twins : ((s.H q).map π₀).map s.j = C (s.j s.a)^2 * (s.branch q * (s.branch q).map s.θ.toRingHom) := by
  rw [H,map_compAt,map_compAt]; simp only [RatFunc.algebraMap_C,RatFunc.algebraMap_X]
  rw [compAt, ← map_poly (C : s.Ext →+* s.Ext[X])]
  change ((poly (s.j (kC s.R)) (s.j (kC s.p)) (s.j (kC s.P)) (s.j t₀)).map C).resultant _ 2 2 = _
  have he : (poly (s.j (kC s.R)) (s.j (kC s.p)) (s.j (kC s.P)) (s.j t₀)).map C=
      C (C (s.j s.a))*((X-C (C s.t))*(X-C (C (s.θ.toRingHom s.t)))) := by
    rw [poly_split]; simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_sub,Polynomial.map_X]
  rw [he, resultant_C_mul_left]
  let f : s.Ext[X][X] := X - C (C s.t)
  let g : s.Ext[X][X] := X - C (C (s.θ.toRingHom s.t))
  let v : s.Ext[X][X] := poly (C (s.j (kC q.R))) (C (s.j (kC q.p))) (C (s.j (kC q.P))) X
  have hv : v.natDegree ≤ 2 := natDegree_quadratic_le ..
  have hf : f.natDegree=1 := natDegree_X_sub_C _
  have hg : g.natDegree=1 := natDegree_X_sub_C _
  have h := resultant_mul_left f g v 2 hv
  rw [hf,hg] at h
  change C (s.j s.a)^2 * ((f*g).resultant v 2 2) = _
  rw [h,resultant_X_sub_C_left _ _ _ hv,resultant_X_sub_C_left _ _ _ hv]
  simp only [v,eval_poly_at_C,branch,map_poly,θ_j]

lemma irreducible_H (hR : s.R=q.R) (hpq : delta s.R s.p s.P q.p ≠ 0) (hQ : q.p*q.P+q.R ≠ 2) :
    Irreducible ((s.H q).map π₀) := by
  apply irred_of_twins s.j s.θ (RingHom.ext fun z => s.θ_j z) (RingHom.ext fun z => star_star z)
    _ _ (s.branch_ir q hR hpq) (s.branch_deg q) (s.branch_not_associated q hQ)
  rw [proj_twins]; apply associated_unit_mul_left
  exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (s.j.injective.ne s.a_ne))).pow _

lemma deg_H : (s.H q).natDegree = 4 := by
  have ha := (map_ne_zero_iff _ s.j.injective).mpr s.a_ne
  have hb : s.branch q ≠ 0 := by intro e; have hh := s.branch_deg q; simp [e] at hh
  have H := congrArg natDegree (s.proj_twins q)
  rw [natDegree_map_eq_of_injective s.j.injective,natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℂ)] at H
  rw [← map_pow,natDegree_C_mul (pow_ne_zero _ ha),natDegree_mul hb ((Polynomial.map_ne_zero_iff s.θ.injective).mpr hb),natDegree_map,s.branch_deg] at H
  exact H

end Site
end Erdos104.RadiusPair
