import Submission.Proof.FiberSweepSurface
import Submission.Proof.FiberSweepDirection

/-! Matching the split-coefficient Taylor test to an actual Cartesian
polynomial. A real shear straightens the selected ray to the vertical axis.
The base chart is represented by two linear biforms in `(z,conj z)`. -/
namespace Research104.FiberSweep
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

private abbrev exponent := Fin 4 →₀ ℕ
private def uv (m : exponent) : ℕ×ℕ := (m 2,m 3)

def collectWall (p : Polar.P4) (s t : Bi) : Wall where
  terms := p.support.image uv
  base j := ∑ m ∈ p.support with uv m=j, C (C ((MvPolynomial.coeff m p:ℝ):ℂ))*s^(m 0)*t^(m 1)

private theorem total {p : Polar.P4} {L : ℕ} (h : p.totalDegree≤L) {m : exponent} (hm : m ∈ p.support) :
    m 0+m 1+m 2+m 3 ≤ L := by
  have lim := (MvPolynomial.le_totalDegree hm).trans h
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four] at lim; omega

theorem collect_bounded (p : Polar.P4) {s t : Bi} (hs : Box 1 s) (ht : Box 1 t) {L : ℕ} (h : p.totalDegree≤L) :
    (collectWall p s t).Bounded L := by
  intro j hj; obtain ⟨m,hm,rfl⟩ := mem_image.mp hj; refine ⟨by dsimp [uv]; have := total h hm; omega,?_⟩
  apply Box.sum; intro a ha; have H := ((Box.scalar ((MvPolynomial.coeff a p:ℝ):ℂ)).mul (hs.pow (a 0))).mul (ht.pow (a 1))
  apply H.mono; have b := total h (mem_filter.mp ha).1; simp; omega

theorem collect_eval (p : Polar.P4) (s t : Bi) (x : ℂ) (z w u v : ℝ) (hs : atBase x s=z) (ht : atBase x t=w) :
    (collectWall p s t).value x u v = (MvPolynomial.eval ![z,w,u,v] p:ℝ) := by
  let a (m : exponent) : ℂ := (MvPolynomial.coeff m p:ℝ)*(z:ℂ)^m 0*(w:ℂ)^m 1*(u:ℂ)^m 2*(v:ℂ)^m 3
  have sc (c : ℂ) : atBase x (C (C c))=c := by simp [atBase]
  calc
    _ = ∑ j ∈ p.support.image uv, ∑ m ∈ p.support with uv m=j, a m := by
      simp only [Wall.value,collectWall,map_sum,map_mul,map_pow,sc,hs,ht,sum_mul]
      apply sum_congr rfl; intro j _; apply sum_congr rfl; intro m hm; rw [←(mem_filter.mp hm).2]; rfl
    _ = ∑ m ∈ p.support, a m := sum_fiberwise_of_maps_to (fun m hm => mem_image_of_mem _ hm) a
    _ = _ := by
      conv_rhs => rw [p.as_sum,map_sum,Complex.ofReal_sum]
      apply sum_congr rfl; intro m _
      rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_four]; simp [a]; ring

def straighten (c : ℝ) : Polar.P4 →+* Polar.P4 :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 3,MvPolynomial.X 2+MvPolynomial.C c*MvPolynomial.X 3]

theorem straighten_eval (c : ℝ) (p : Polar.P4) (s t u v : ℝ) :
    MvPolynomial.eval ![s,t,u,v] (straighten c p)=MvPolynomial.eval ![s,t,v,u+c*v] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [straighten]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,hp,map_mul]; congr 1; fin_cases i <;> simp [straighten]

theorem straighten_degree (c : ℝ) (p : Polar.P4) : (straighten c p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le; intro m hm
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod]
  apply (MvPolynomial.totalDegree_mul ..).trans
  have sc (r : ℝ) : straighten c (MvPolynomial.C r) = MvPolynomial.C r := by simp [straighten]
  rw [sc,MvPolynomial.totalDegree_C,zero_add]
  apply (MvPolynomial.totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ i, m i := by
      apply sum_le_sum; intro i _; rw [map_pow]; apply (MvPolynomial.totalDegree_pow ..).trans
      suffices h : ((straighten c) (MvPolynomial.X i)).totalDegree ≤ 1 by simpa using Nat.mul_le_mul_left (m i) h
      fin_cases i <;> simp [straighten]; exact (MvPolynomial.totalDegree_add ..).trans (max_le (by simp) ((MvPolynomial.totalDegree_mul ..).trans (by simp)))
    _ ≤ _ := by have h := MvPolynomial.le_totalDegree hm; rw [Finsupp.sum_fintype _ _ (by simp)] at h; exact h

/-- The original Taylor polynomial, not just its sign at some test sites.
`v-c*u` is unchanged by the ray, and the new height is the old `u`. -/
theorem same_ray (p : Polar.P4) (s t : Bi) (x : ℂ) (z w u v c : ℝ) (hs : atBase x s=z) (ht : atBase x t=w) :
    ((Polar.profile ![z,w,v-c*u,u] (straighten c p)).map Complex.ofRealHom)=(collectWall p s t).ray x u v c := by
  let A := Polar.profile ![z,w,v-c*u,u] (straighten c p)
  let B := (collectWall p s t).ray x (u:ℂ) v c
  change A.map Complex.ofRealHom = B
  by_contra bad
  obtain ⟨r,_,hr⟩ := (Set.Ioo_infinite (by norm_num : (0:ℝ)<1)).exists_notMem_finset
    (((A.map Complex.ofRealHom-B).roots.toFinset).preimage (fun r : ℝ => (r:ℂ)) Complex.ofReal_injective.injOn)
  apply hr; rw [Finset.mem_preimage,Multiset.mem_toFinset,mem_roots (sub_ne_zero.mpr bad)]
  change (A.map Complex.ofRealHom-B).eval (r:ℂ)=0
  rw [eval_sub,sub_eq_zero,show (r:ℂ)=Complex.ofRealHom r from rfl,eval_map_apply]
  change ↑(A.eval r) = B.eval (r:ℂ)
  rw [Wall.eval_ray,←Complex.ofReal_add,←Complex.ofReal_mul,←Complex.ofReal_add,collect_eval p s t _ _ _ _ _ hs ht]
  dsimp only [A]; rw [Polar.profile_val]; have sh : Polar.shift ![z,w,v-c*u,u] r=![z,w,v-c*u,u+r] := by funext i; fin_cases i <;> rfl
  rw [sh,straighten_eval,show v-c*u+c*(u+r)=v+c*r by ring]

end
end Research104.FiberSweep
