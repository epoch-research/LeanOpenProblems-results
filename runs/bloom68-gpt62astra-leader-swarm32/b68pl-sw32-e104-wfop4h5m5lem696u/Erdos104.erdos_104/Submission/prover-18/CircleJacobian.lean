import Submission.BlockDesign

/-! # Rank of the actual rich-circle constraint Jacobian at an ordinary snapshot

The gradient can be computed with a fixed snapshot-dependent translation of the
coordinates in each row. The translated equation remains identically valid on
**every** unit-circle incidence motion, not only to first order at the snapshot.
-/

noncomputable section
namespace Erdos104.CircleJacobian
open MvPolynomial Finset

section Algebra
variable {R S : Type*} [CommRing R] [CommRing S]
abbrev Pt (R : Type*) := R × R

def ip (v w : Pt R) : R := v.1*w.1+v.2*w.2
def wedge (v w : Pt R) : R := v.1*w.2-v.2*w.1
def norm2 (v : Pt R) : R := v.1^2+v.2^2
def err (v : Pt R) : R := norm2 v-1

def weight (v : Fin 3 → Pt R) (j : Fin 3) : R := wedge (v (j+1)) (v (j+2))
def area (v : Fin 3 → Pt R) : R := ∑ j, weight v j
def ci (v : Fin 3 → Pt R) : R := ∑ j, weight v j*err (v j)
def cx (v : Fin 3 → Pt R) : R := (err (v 1)-err (v 0))*((v 2).2-(v 0).2) -
    (err (v 2)-err (v 0))*((v 1).2-(v 0).2)
def cy (v : Fin 3 → Pt R) : R := (err (v 2)-err (v 0))*((v 1).1-(v 0).1) -
    (err (v 1)-err (v 0))*((v 2).1-(v 0).1)

def score (v : Fin 3 → Pt R) : R := (cx v)^2+(cy v)^2+4*area v*ci v

/-- Polynomial circumradius test is zero whenever there is a center `w`
with three unit spokes. This direction holds even at degenerate triples. -/
theorem score_vanish (v : Fin 3 → Pt R) (w : Pt R) (h : ∀ j, norm2 (v j-w) = 1) : score v = 0 := by
  have h' (j : Fin 3) : err (v j) = 2*ip (v j) w-norm2 w := by
    have := h j; dsimp [err,ip,norm2] at this ⊢; linear_combination this
  have wx : cx v = 2*(area v)*w.1 := by
    simp only [cx,h',ip,area,weight,wedge,Fin.sum_univ_three,show (1:Fin 3)+1=2 from rfl,show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl,zero_add]; ring
  have wy : cy v = 2*(area v)*w.2 := by
    simp only [cy,h',ip,area,weight,wedge,Fin.sum_univ_three,show (1:Fin 3)+1=2 from rfl,show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl,zero_add]; ring
  have wc : ci v = -(area v)*norm2 w := by
    simp only [ci,h',ip,area,weight,wedge,Fin.sum_univ_three,show (1:Fin 3)+1=2 from rfl,show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl,zero_add]; ring
  rw [score,wx,wy,wc,norm2]; ring

/-- Coordinatewise mapping commutes with the entire fixed row. -/
lemma map_score (f : R →+* S) (v : Fin 3 → Pt R) : f (score v) =
    score (fun j => (f (v j).1,f (v j).2)) := by
  simp [score,cx,cy,area,ci,err,norm2,weight,wedge,map_ofNat]
end Algebra

section Polynomial
variable {I R S : Type*} [CommRing R] [CommRing S]

def localX (o : Pt R) (i : I) : Pt (MvPolynomial (I × Bool) R) :=
  (X (i,false)-C o.1, X (i,true)-C o.2)

def equation (idx : Fin 3 → I) (o : Pt R) : MvPolynomial (I × Bool) R :=
  score (fun j => localX o (idx j))

def pts (x : I × Bool → R) (i : I) : Pt R := (x (i,false),x (i,true))

lemma equation_zero (f : R →+* S) (idx : Fin 3 → I) (o : Pt R) (x : I × Bool → S) (w : Pt S)
    (h : ∀ j, norm2 (pts x (idx j)-w)=1) : eval₂ f x (equation idx o)=0 := by
  change eval₂Hom f x (score _) = 0
  rw [map_score]
  apply score_vanish _ (w-(f o.1, f o.2)); intro j
  simpa [localX,pts,norm2] using h j

lemma jet {σ : Type*} (f : MvPolynomial σ R →+* S)
    (v : Fin 3 → Pt (MvPolynomial σ R)) (u : σ) (h : ∀ j, f (err (v j)) = 0) :
    f (pderiv u (score v)) = (4*f (area v)) * ∑ j, f (weight v j)*f (pderiv u (err (v j))) := by
  have hx : f (cx v)=0 := by simp [cx,h]
  have hy : f (cy v)=0 := by simp [cy,h]
  have hi : f (ci v)=0 := by simp [ci,h]
  have h' : f (pderiv u (ci v)) = ∑ j, f (weight v j)*f (pderiv u (err (v j))) := by
    simp [ci,h]
  simp [score,hx,hy,hi,h',map_ofNat]
end Polynomial


section Syntactic
variable {I R : Type*} [CommRing R]

/-- Translation of the reference origin leaves the row equation *identically*
unchanged, so that different snapshots have exactly the same polynomial row. -/
theorem score_shift (v : Fin 3 → Pt R) (o : Pt R) : score (fun j => v j-o) = score v := by
  let u (j) := v j-o
  have he (j) : err (u j) = err (v j)-2*ip o (v j)+norm2 o := by dsimp [u,err,norm2,ip]; ring
  have hA : area u = area v := by dsimp [u,area]; simp only [Fin.sum_univ_three]; dsimp [weight,wedge]; ring
  have hX : cx u = cx v - 2*area v*o.1 := by
    dsimp only [cx]; simp only [he,area,Fin.sum_univ_three]; dsimp [u,weight,wedge,ip,norm2]; ring
  have hY : cy u = cy v - 2*area v*o.2 := by
    dsimp only [cy]; simp only [he,area,Fin.sum_univ_three]; dsimp [u,weight,wedge,ip,norm2]; ring
  have hi : ci u = ci v + cx v*o.1+cy v*o.2-area v*norm2 o := by
    dsimp only [ci,area,cx,cy]; simp only [he,Fin.sum_univ_three]; dsimp [u,weight,wedge,ip,norm2]; ring
  change score u = score v
  dsimp only [score]; rw [hA,hX,hY,hi,norm2]; ring

def template : MvPolynomial (Fin 3 × Bool) ℤ := score (fun j => (X (j,false),X (j,true)))

/-- Every row, with arbitrary fixed ordinary center, is the substitution of
SIX variables in one constant integer polynomial independent of all data. -/
theorem template_eq (idx : Fin 3 → I) (o : Pt R) : equation idx o =
    rename (fun jv : Fin 3 × Bool => (idx jv.1,jv.2)) (MvPolynomial.map (Int.castRingHom R) template) := by
  let v (j : Fin 3) : Pt (MvPolynomial (I×Bool) R) := (X (idx j,false),X (idx j,true))
  let z (j : Fin 3) : Pt (MvPolynomial (Fin 3×Bool) ℤ) := (X (j,false),X (j,true))
  let f := (rename (R:=R) (fun jv : Fin 3 × Bool => (idx jv.1,jv.2))).toRingHom.comp
    (MvPolynomial.map (Int.castRingHom R))
  have hv : (fun j => localX o (idx j)) = (fun j => v j-(C o.1,C o.2)) := rfl
  unfold equation; rw [hv,score_shift]
  have hz : score (fun j => (f (z j).1,f (z j).2)) = score v := by
    simp only [f,z,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_X,rename_X,v]
  have h := hz.symm.trans (map_score f z).symm
  exact h
end Syntactic

section Shape

def proj {R : Type*} (p : Pt R) (v : Bool) := if v then p.2 else p.1

theorem norm2_eq_zero {u : Pt ℝ} : norm2 u=0 ↔ u=0 := by
  constructor
  · intro h; dsimp [norm2] at h
    apply Prod.ext <;> dsimp
    · nlinarith [sq_nonneg u.2]
    · nlinarith [sq_nonneg u.1]
  · rintro rfl; norm_num [norm2]

private lemma lagrange (a b : Pt ℝ) : norm2 a*norm2 b = (ip a b)^2 + (wedge a b)^2 := by
  dsimp [norm2,ip,wedge]; ring

/-- Unit vectors on a common line are equal or antipodal. -/
theorem parallel_unit {a b : Pt ℝ} (ha : norm2 a=1) (hb : norm2 b=1) (h : wedge a b=0) :
    a=b ∨ a= -b := by
  have hs := lagrange a b; rw [ha,hb,h] at hs
  have h' : (ip a b - 1) * (ip a b + 1)=0 := by linarith only [hs]
  rcases mul_eq_zero.mp h' with h|h
  · left; apply sub_eq_zero.1; apply norm2_eq_zero.1
    dsimp [norm2,ip] at *; linear_combination ha+hb-2*h
  · right; apply eq_neg_of_add_eq_zero_left; apply norm2_eq_zero.1
    dsimp [norm2,ip] at *; linear_combination ha+hb+2*h

/-- Two distinct sites admit at most the two reflected unit centers. -/
theorem centers_eq_or_reflected {a b r s : Pt ℝ} (hab : a≠b)
    (ha : norm2 (a-r)=1) (hb : norm2 (b-r)=1) (hc : norm2 (a-s)=1) (hd : norm2 (b-s)=1) :
    r=s ∨ s=a+b-r := by
  let d := a-b; let u := r-s; let v := r+s-(a+b)
  have hdu : ip d u=0 := by dsimp [d,u,ip,norm2] at *; linear_combination (hb-ha+hc-hd)/2
  have hdv : ip d v=0 := by dsimp [d,v,ip,norm2] at *; linear_combination (hb-ha+hd-hc)/2
  have huv : ip u v=0 := by dsimp [u,v,ip,norm2] at *; linear_combination (ha-hc+hb-hd)/2
  have hp : norm2 d ≠0 := by simpa [norm2_eq_zero,d,sub_eq_zero] using hab
  have hw : norm2 d * wedge u v=0 := by
    dsimp [ip,wedge,norm2] at *; linear_combination (d.1*v.2-d.2*v.1)*hdu - (d.1*u.2-d.2*u.1)*hdv
  have h := lagrange u v; rw [huv,(mul_eq_zero.mp hw).resolve_left hp] at h; norm_num at h
  rcases h with h|h
  · exact Or.inl (sub_eq_zero.mp (norm2_eq_zero.mp h))
  · right; have hz : r+s = a+b := sub_eq_zero.mp (norm2_eq_zero.mp h)
    exact eq_sub_of_add_eq' hz

private lemma gram_param {a b : Pt ℝ} (ha : a≠0) (h : wedge a b=0) :
    ∃ k:ℝ, b.1=k*a.1 ∧ b.2=k*a.2 := by
  dsimp [wedge] at h
  by_cases hz : a.1=0
  · have hy : a.2≠0 := fun h2 => ha (Prod.ext hz h2)
    rw [hz,zero_mul,zero_sub,neg_eq_zero] at h
    refine ⟨b.2/a.2,by rw [hz,mul_zero,(mul_eq_zero.mp h).resolve_left hy],by field_simp⟩
  · refine ⟨b.1/a.1,by field_simp,?_⟩; field_simp; linear_combination h

theorem area_ne {a : Fin 3 → Pt ℝ} (h : Function.Injective a) (hs : ∀ j, norm2 (a j)=1) : area a ≠0 := by
  have H : area a = wedge (a 1-a 0) (a 2-a 0) := by
    dsimp [area]; rw [Fin.sum_univ_three]; dsimp [weight,wedge]; ring
  rw [H]; intro hw
  let u := a 1 - a 0; let v := a 2 - a 0
  have hu : u≠0 := fun f => (by decide : (1:Fin 3) ≠ 0) (h (sub_eq_zero.mp f))
  obtain ⟨k,hkx,hky⟩ := gram_param hu hw
  have hk : v=(k*u.1,k*u.2) := Prod.ext hkx hky
  have he1 : norm2 (a 0+u)=1 := by rw [show a 0+u=a 1 by dsimp [u]; abel]; exact hs _
  have he2 : norm2 (a 0+(k*u.1,k*u.2))=1 := by rw [← hk,show a 0+v=a 2 by dsimp [v]; abel]; exact hs _
  have he0 := hs 0
  have h0 : k*(k-1)*norm2 u=0 := by
    dsimp [norm2] at he1 he2 he0 ⊢; linear_combination he2-k*he1+(k-1)*he0
  have hk' := (mul_eq_zero.mp h0).resolve_right (fun hh => hu (norm2_eq_zero.mp hh))
  rcases mul_eq_zero.mp hk' with he|he
  · simp [he] at hk; exact (by decide : (2:Fin 3) ≠ 0) (h (sub_eq_zero.mp (show v=0 from hk)))
  · rw [sub_eq_zero.mp he,one_mul,one_mul] at hk
    exact (by decide : (2:Fin 3) ≠ 1) (h (sub_left_inj.mp (show a 2-a 0=a 1-a 0 from hk)))
end Shape


section Snapshot
variable {R I E : Type*} [CommRing R]

lemma derr (x : I×Bool → R) (o : Pt R) (i k : I) (v : Bool) [DecidableEq I] :
    eval x (pderiv (k,v) (err (localX o i))) =
    if i=k then 2*proj (pts x i-o) v else 0 := by
  by_cases h : i=k
  · subst k; cases v <;> simp [err,norm2,localX,pts,proj,two_mul]
  · cases v <;> simp [err,norm2,localX,h]

/-- Exact ordinary partials; row coefficients are radial with a nonzero
factor at every slot of a nondegenerate, nondiametric marked triple. -/
lemma gradient_sum (x : I×Bool → R) (o : Pt R) (idx : Fin 3 → I)
    (h : ∀ j, norm2 (pts x (idx j)-o) = 1) (i : I) (v : Bool) [DecidableEq I] :
    eval x (pderiv (i,v) (equation idx o)) =
    4*area (fun j => pts x (idx j)-o) *
      ∑ j, weight (fun j => pts x (idx j)-o) j * (if idx j=i then 2*proj (pts x i-o) v else 0) := by
  have e (j) : eval x (err (localX o (idx j)))=0 := by
    simpa [err,localX,norm2,pts,sub_eq_zero] using h j
  rw [equation,jet (eval x) _ (i,v) e]
  simp only [area,weight,wedge, map_sum,map_sub,map_mul,localX,Prod.fst_sub,Prod.snd_sub,eval_X,eval_C,pts]
  congr 1; apply sum_congr rfl; intro j _
  rw [show err (_,_) = err (localX o (idx j)) from rfl, derr]; split_ifs with h <;> simp_all [pts]

/-- The only metric inequality assumptions are at this one snapshot. -/
structure Snapshot (E I : Type*) where
  x : I × Bool → ℝ
  o : E → Pt ℝ
  idx : E → Fin 3 → I
  sites_inj : Function.Injective (pts x)
  centers_inj : Function.Injective o
  idx_inj : ∀ e, Function.Injective (idx e)
  hit : ∀ e j, norm2 (pts x (idx e j) - o e) = 1
  notOpp : ∀ e j k, j≠k → pts x (idx e j) - o e ≠ -(pts x (idx e k) - o e)

namespace Snapshot
variable (s : Snapshot E I)

def Jac : Matrix E (I×Bool) ℝ := fun e c => eval s.x (pderiv c (equation (s.idx e) (s.o e)))

def spokes (e : E) (j : Fin 3) : Pt ℝ := pts s.x (s.idx e j)-s.o e

lemma spoke_inj (e : E) : Function.Injective (s.spokes e) :=
    fun _ _ h => s.idx_inj e (s.sites_inj (sub_left_inj.mp h))

lemma wedge_ne (e : E) {j k : Fin 3} (hjk : j≠k) : wedge (s.spokes e j) (s.spokes e k) ≠0 := by
  intro he; rcases parallel_unit (s.hit e j) (s.hit e k) he with h|h
  · exact hjk (s.spoke_inj e h)
  · exact s.notOpp e j k hjk h

lemma coeff_nonzero (e : E) (j : Fin 3) : 8*area (s.spokes e)*weight (s.spokes e) j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (area_ne (s.spoke_inj e) (s.hit e)))
      (s.wedge_ne e (show j+1 ≠ j+2 by fin_cases j <;> decide))

lemma grad_hit (e : E) (j : Fin 3) (v : Bool) : s.Jac e (s.idx e j,v) =
    (8*area (s.spokes e)*weight (s.spokes e) j) * proj (s.spokes e j) v := by
  classical
  rw [Jac,gradient_sum s.x _ _ (s.hit e)]
  simp only [(s.idx_inj e).eq_iff, mul_ite, mul_zero, sum_ite_eq',mem_univ, if_true, spokes]
  change 4*area (s.spokes e)*(weight (s.spokes e) j*(2*proj (s.spokes e j) v)) =
    (8*area (s.spokes e)*weight (s.spokes e) j)*proj (s.spokes e j) v
  ring

lemma grad_miss (e : E) (i : I) (he : ∀ j, s.idx e j ≠ i) (v : Bool) : s.Jac e (i,v)=0 := by
  classical
  rw [Jac,gradient_sum s.x _ _ (s.hit e)]
  simp [he]
end Snapshot
end Snapshot

namespace Snapshot
variable {E I : Type*} [Fintype E] [Fintype I] (s : Snapshot E I)

def sites (e : E) : Finset I := by classical exact univ.image (s.idx e)
def star (i : I) : Finset E := by classical exact univ.filter (fun e => i∈s.sites e)

omit [Fintype I] in
lemma mem_star {i : I} {e : E} : e∈s.star i ↔ ∃ j, s.idx e j=i := by
  classical
  simp [star,sites]

private lemma two_image {T S : Type*} (g : T → S) (hg : Function.Injective g) (A : Finset T) (a b : S)
    (h : ∀ e∈A, g e=a ∨ g e=b) : A.card ≤ 2 := by
  classical
  refine (card_le_card_of_injOn g (t:={a,b}) (fun e he => by simpa using h e he) hg.injOn).trans ?_
  exact card_insert_le _ _ |>.trans (by simp)

omit [Fintype I] in
lemma pair_cap [DecidableEq E] {i j : I} (hij : i≠j) : (s.star i ∩ s.star j).card ≤ 2 := by
  classical
  by_cases h : (s.star i ∩ s.star j).Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨a,ha⟩ := s.mem_star.mp (mem_inter.mp he).1
    obtain ⟨b,hb⟩ := s.mem_star.mp (mem_inter.mp he).2
    apply two_image s.o s.centers_inj _ (s.o e) (pts s.x i+pts s.x j-s.o e)
    intro f hf
    obtain ⟨c,hc⟩ := s.mem_star.mp (mem_inter.mp hf).1
    obtain ⟨d,hd⟩ := s.mem_star.mp (mem_inter.mp hf).2
    obtain h'|h' := centers_eq_or_reflected (s.sites_inj.ne hij)
      (ha ▸ s.hit e a) (hb ▸ s.hit e b) (hc ▸ s.hit f c) (hd ▸ s.hit f d)
    · exact Or.inl h'.symm
    · exact Or.inr h'
  · simp [not_nonempty_iff_eq_empty.mp h]

omit [Fintype I] in
/-- Distinct centers through one site mean that each radial normal is
proportional to at most two radial normals, including itself. The
nonzero gradient coefficients ensure that this remains true for rows. -/
lemma gradient_parallel_two (i : I) {e : E} (he : e∈s.star i) : ∃ T : Finset E, T.card≤2 ∧
    ∀ f∈s.star i, s.Jac e (i,false)*s.Jac f (i,true)-s.Jac f (i,false)*s.Jac e (i,true)=0 → f∈T := by
  classical
  let p := pts s.x i
  let T := (s.star i).filter (fun f => s.o f=s.o e ∨ s.o f=p+p-s.o e)
  refine ⟨T,two_image s.o s.centers_inj T (s.o e) (p+p-s.o e) (fun f hf => (mem_filter.mp hf).2),?_⟩
  intro f hf zero
  obtain ⟨j,hj⟩ := s.mem_star.mp he
  obtain ⟨k,hk⟩ := s.mem_star.mp hf
  let W (g:E) (t:Fin 3) := 8*area (s.spokes g)*weight (s.spokes g) t
  have je (z : Bool) : s.Jac e (i,z)=W e j * proj (p-s.o e) z := by
    simpa only [W,spokes,hj,p] using s.grad_hit e j z
  have jf (z : Bool) : s.Jac f (i,z)=W f k * proj (p-s.o f) z := by
    simpa only [W,spokes,hk,p] using s.grad_hit f k z
  rw [je,je,jf,jf] at zero
  have hw : W e j * W f k * wedge (p-s.o e) (p-s.o f) = 0 := by dsimp [wedge,proj] at *; linear_combination zero
  have eqv := parallel_unit (show norm2 (p-s.o e)=1 by simpa [p,hj] using s.hit e j)
      (show norm2 (p-s.o f)=1 by simpa [p,hk] using s.hit f k)
      ((mul_eq_zero.mp hw).resolve_left (mul_ne_zero (s.coeff_nonzero e j) (s.coeff_nonzero f k)))
  refine mem_filter.mpr ⟨hf,eqv.imp (fun h => ?_) (fun h => ?_)⟩
  · exact (sub_right_inj.mp h).symm
  · calc s.o f = -(p-s.o f)+p := by abel
         _ = (p-s.o e)+p := by rw [h]
         _ = _ := by abel

/-- A dense non-antipodal ordinary framework imposes rank `2n-O(n/k)`
through sparse polynomial equations on the actual site coordinates. -/
theorem rank_jac (k : ℕ) (hk : 0<k) (hmin : ∀ i, 2*k+2 ≤ (s.star i).card) :
    2*(Fintype.card I:ℝ) ≤ s.Jac.rank + 48*Fintype.card I/k := by
  classical
  apply (by norm_num : (8:ℝ)*(3*2)=48) ▸ (Erdos104.BlockDesign.design_rank s.Jac s.star 3 2 2 k hk ?_ ?_ ?_ hmin ?_)
  · intro e i h; by_contra hm
    have hn : ∀ j, s.idx e j ≠ i := fun j hj => hm (s.mem_star.2 ⟨j,hj⟩)
    exact h.elim (fun h1 => h1 (s.grad_miss e i hn _)) (fun h2 => h2 (s.grad_miss e i hn _))
  · intro e; refine ⟨s.sites e, ?_,fun i hi => ?_⟩
    · exact (card_image_le).trans (by simp)
    · simpa [sites] using (s.mem_star.mp hi)
  · intro i j hij; exact ⟨_,s.pair_cap hij,fun _ hi hj => mem_inter.mpr ⟨hi,hj⟩⟩
  · exact s.gradient_parallel_two
end Snapshot
end Erdos104.CircleJacobian
