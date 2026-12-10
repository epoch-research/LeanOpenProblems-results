import Submission.SameProfile

/-! # Canonical parabolic scales for opposite polar sites

No connectivity or completeness assumptions. All finite mark sets either
have one abscissa (a sparse base case), or carry a scale attained at an
actual pole/center difference. The stars of both finite roles have total
sheared height at most the square of this scale. -/
namespace Erdos104.ParabolicScale
open Finset PolarIntersection StrictSpokes FixedSpokes MacroSlopes ShearWindows SameProfile ShearDirections
variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v:Valuation F Γ)

structure Family (I A B C F:Type*) where
  a : I→A
  b : I→B
  c : I→C
  pa : A→F×F
  pb : B→F×F
  pc : C→F×F
  q : I→F×F

variable (P:Family I A B C F)
def Family.bz (e:I) := (P.pb (P.b e)).1
def Family.cz (e:I) := (P.pc (P.c e)).1
def Family.z (e:I) := (P.q e).1
def Family.w (e:I) := (P.q e).2

def Family.flip : Family I A C B F := ⟨P.a,P.c,P.b,P.pa,P.pc,P.pb,P.q⟩

/-- A macro pair of antipodal pole residues, written in raw field coordinates. -/
structure Opp (r o y:F) (e:I) : Prop where
  ha : Hit (P.pa (P.a e)) (P.q e)
  hb : Hit (P.pb (P.b e)) (P.q e)
  hc : Hit (P.pc (P.c e)) (P.q e)
  ra : radius v (P.pa (P.a e)) (P.q e)<1
  znear : v (P.z e-o)<1
  wnear : v (P.w e-y)<1
  bnear : v (P.bz e-r)<1
  cnear : v (P.cz e-(2*o-r))<1

lemma Opp.flip {r o y:F} {e:I} (m:Opp v P r o y e) : Opp v P.flip (2*o-r) o y e :=
  ⟨m.ha,m.hc,m.hb,m.ra,m.znear,m.wnear,m.cnear,by simpa only [sub_sub_cancel,Family.flip,Family.cz,Family.bz] using m.bnear⟩

def offset (t:Bool) (s o z:F) := if t then z-s else z-(2*o-s)
def rawY (s:F) (q:F×F) := wr (PolarSecant.graph s 0) q

structure Scale (E:Finset I) (o s μ:F) : Prop where
  unit : v (s-o)=1
  nonzero : μ≠0
  small : v μ<1
  zbound : ∀e∈E,v (P.z e-o)≤v μ
  bbound : ∀e∈E,v (offset true s o (P.bz e))≤v μ
  cbound : ∀e∈E,v (offset false s o (P.cz e))≤v μ

lemma in_ball {x y o:F} {r:Γ} (hx:v (x-o)≤r) (hy:v (y-o)≤r) : v (x-y)≤r :=
  (ultra v x o y).trans (max_le hx ((v.map_sub_swap ..).trans_le hy))

lemma in_ball' {x y o:F} {r:Γ} (hx:v (x-o)<r) (hy:v (y-o)<r) : v (x-y)<r :=
  (ultra v x o y).trans_lt (max_lt hx ((v.map_sub_swap ..).trans_lt hy))

lemma norm_opposite {r s o x:F} (hs:v (s-r)<1) (hx:v (x-o)<1) : v ((2*x-s)-(2*o-r))<1 := by
  have ht : v (2:F)≤1 := by
    rw [show (2:F)=1+1 by norm_num]; simpa only [map_one,max_self] using map_add_le_max v 1 1
  rw [show (2*x-s)-(2*o-r)=2*(x-o)-(s-r) by ring]
  have h := ultra v (2*(x-o)) 0 (s-r)
  rw [sub_zero,zero_sub,v.map_neg] at h
  exact h.trans_lt (max_lt ((v.map_mul ..).trans_le ((mul_le_mul' ht le_rfl).trans_eq (one_mul _))|>.trans_lt hx) hs)

lemma first_unit {r o z x:F} (hu:v (r-o)=1) (hb:v (z-r)<1) (hx:v (x-o)<1) : v (z-x)=1 := by
  have h := pole_unit v hu hb
  exact ((shell v z o x (by rwa [v.map_sub_swap o x,h])).trans h)

include v in
lemma sparse {E:Finset I} (o:F) (h:∀e∈E,P.z e=o) (inj:Set.InjOn P.q (E:Set I))
    (hit:∀e∈E,Hit (P.pb (P.b e)) (P.q e)) [DecidableEq B] : E.card=(E.image P.b).card := by
  apply (card_image_of_injOn ?_).symm
  intro e he f hf hb
  by_contra ne
  have hh := (hit_coords_ne v (hit e he) (hb.symm ▸ hit f hf) (fun h ↦ ne (inj he hf h))).1
  exact hh ((h e he).trans (h f hf).symm)

/-- The frozen abscissa and reference pole are from the same actual mark;
alternatively an arbitrary prescribed true mark may anchor the chart. -/
theorem scale_or_sparse [DecidableEq B] (E:Finset I) (t:I) (ht:t∈E) (r o y:F) (hu:v (r-o)=1)
    (all:∀e∈E,Opp v P r o y e) (inj:Set.InjOn P.q (E:Set I)) :
    E.card=(E.image P.b).card ∨ ∃μ:F, Scale v P E (P.z t) (P.bz t) μ ∧
      ∃e∈E,v (P.z e-P.z t)=v μ ∨ v (offset true (P.bz t) (P.z t) (P.bz e))=v μ ∨
       v (offset false (P.bz t) (P.z t) (P.cz e))=v μ := by
  classical
  let s := P.bz t
  let O := P.z t
  let x (e:I) := P.z e-O
  let u (e:I) := offset true s O (P.bz e)
  let w (e:I) := offset false s O (P.cz e)
  let Z := (E.image x ∪ E.image u) ∪ E.image w
  obtain ⟨μ,hμ,hmax⟩ := Z.exists_max_image v ⟨x t,mem_union_left _ (mem_union_left _ (mem_image_of_mem _ ht))⟩
  have cover : (∃e∈E,x e=μ) ∨ (∃e∈E,u e=μ) ∨ (∃e∈E,w e=μ) := by
    simpa only [Z,mem_union,mem_image,or_assoc] using hμ
  have bx (e) (he:e∈E) : v (x e)≤v μ := hmax _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ he)))
  have bu (e) (he:e∈E) : v (u e)≤v μ := hmax _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ he)))
  have bw (e) (he:e∈E) : v (w e)≤v μ := hmax _ (mem_union_right _ (mem_image_of_mem _ he))
  by_cases zero : μ=0
  · exact Or.inl (sparse v P O (fun e he ↦ sub_eq_zero.mp (v.zero_iff.mp (le_antisymm ((bx e he).trans_eq (by simp [zero])) zero_le))) inj (fun e he ↦ (all e he).hb))
  have mt := all t ht
  have hsm (e) (he:e∈E) : v (x e)<1 ∧ v (u e)<1 ∧ v (w e)<1 := by
    have m := all e he
    exact ⟨in_ball' v m.znear mt.znear,in_ball' v m.bnear mt.bnear,in_ball' v m.cnear (norm_opposite v mt.bnear mt.znear)⟩
  have hμ' : v μ<1 := by rcases cover with ⟨e,he,rfl⟩|⟨e,he,rfl⟩|⟨e,he,rfl⟩; exacts [(hsm e he).1,(hsm e he).2.1,(hsm e he).2.2]
  refine Or.inr ⟨μ,⟨first_unit v hu mt.bnear mt.znear,zero,hμ',bx,bu,bw⟩,?_⟩
  rcases cover with ⟨e,he,rfl⟩|⟨e,he,rfl⟩|⟨e,he,rfl⟩
  exacts [⟨e,he,Or.inl rfl⟩,⟨e,he,Or.inr (Or.inl rfl)⟩,⟨e,he,Or.inr (Or.inr rfl)⟩]

def X (o μ:F) (x:F) := (x-o)/μ
def U (t:Bool) (s o μ z:F) := offset t s o z/μ
def Y (s γ μ:F) (p:F×F) := (rawY s p-γ)/μ^2

/-- In the parabolic chart, dividing the sheared ordinate by μ² gives
an integral secant coefficient times the scaled abscissa difference. -/
theorem secant (t:Bool) (s o μ:F) {d p q:F×F} (hp:Hit d p) (hq:Hit d q)
    (hs:v (s-o)=1) (hm:μ≠0) (hm':v μ<1) (h₁:v (p.1-o)≤v μ) (h₂:v (q.1-o)≤v μ)
    (hd:v (offset t s o d.1)≤v μ) :
    ∃g:v.integer, rawY s p-rawY s q=μ^2*((X o μ p.1-X o μ q.1)*(g:F)) ∧
      IsLocalRing.residue v.integer g=PolarSecant.slope t (red v (s-o)) (red v (U t s o μ d.1)) (red v (X o μ p.1)) (red v (X o μ q.1)) := by
  let S:v.integer := ⟨s-o,hs.le⟩
  let M:v.integer := ⟨μ,hm'.le⟩
  have hh (x:F) (hx:v x≤v μ) : x/μ∈v.integer := by
    apply (v.mem_integer_iff _).mpr; rw [v.map_div]; exact (div_le_one₀ (v.pos_iff.mpr hm)).mpr hx
  let Z:v.integer := ⟨U t s o μ d.1,hh _ hd⟩
  let x:v.integer := ⟨X o μ p.1,hh _ h₁⟩
  let y:v.integer := ⟨X o μ q.1,hh _ h₂⟩
  let ρ := IsLocalRing.residue v.integer
  let ι := v.integer.subtype
  have hr : ρ (S-0)≠0 := by rw [sub_zero]; exact fun h ↦ ((res_zero_iff v).mp h).ne hs
  obtain ⟨g,hg,hg'⟩ := PolarSecant.normalized_secant ρ ι t S 0 M Z x y d.2 0 ((res_zero_iff v).mpr hm') hr
  have hpol : ι (PolarSecant.pole t S 0 M Z)=d.1-o := by
    cases t <;> simp only [PolarSecant.pole,Bool.false_eq_true,↓reduceIte,ι,map_sub,map_add,map_mul,map_ofNat,map_zero,zero_sub,mul_zero,map_neg,Subring.coe_neg,S,M,Z,U,offset,Subring.subtype_apply,Subtype.coe_mk]
      <;> field_simp <;> ring
  have hf (d':v.integer) : ι (PolarSecant.testPoint 0 M d')=μ*(d':F) := by simp [PolarSecant.testPoint,ι,M]
  have hpX : μ*(x:F)=p.1-o := by dsimp [X,x]; field_simp
  have hqX : μ*(y:F)=q.1-o := by dsimp [X,y]; field_simp
  rw [hpol,hf,hf,hpX,hqX] at hg
  have eqg (p:F×F) : PolarSecant.shear (d.1-o) d.2 (s-o) 0 (p.1-o)=PolarSecant.shear d.1 d.2 s 0 p.1 := by
    simp only [PolarSecant.shear,PolarSecant.graph,sub_sub_sub_cancel_right]
  refine ⟨g,?_,?_⟩
  · rw [rawY,rawY,wr_as_shear _ _ hp,wr_as_shear _ _ hq,←eqg p,←eqg q]; exact hg
  · change ρ g = PolarSecant.slope t (red v (S:F)) (red v (Z:F)) (red v (x:F)) (red v (y:F))
    rwa [red_lift v S,red_lift v Z,red_lift v x,red_lift v y,←sub_zero S]

lemma scale_one {μ x:F} (hm:μ≠0) (hx:v x≤v μ) : v (x/μ)≤1 := by rw [v.map_div]; exact (div_le_one₀ (v.pos_iff.mpr hm)).mpr hx

lemma secant_height (t:Bool) (s o μ:F) {d p q:F×F} (hp:Hit d p) (hq:Hit d q)
    (hs:v (s-o)=1) (hm:μ≠0) (hm':v μ<1) (h₁:v (p.1-o)≤v μ) (h₂:v (q.1-o)≤v μ)
    (hd:v (offset t s o d.1)≤v μ) : v (rawY s p-rawY s q)≤(v μ)^2 := by
  obtain ⟨g,hg,-⟩ := secant v t s o μ hp hq hs hm hm' h₁ h₂ hd
  have hx : v (X o μ p.1-X o μ q.1)≤1 := (v.mem_integer_iff _).mp <| v.integer.sub_mem (scale_one v hm h₁) (scale_one v hm h₂)
  rw [hg,v.map_mul,v.map_pow,v.map_mul]
  exact (mul_le_mul' le_rfl ((mul_le_mul' hx ((v.mem_integer_iff _).mp g.2)).trans_eq (one_mul _))).trans_eq (mul_one _)

/-- This canonical class split replaces graph connectivity. Within either
finite star the whole class is fixed; if there is only one class, the
parabolic normalization uses any center's sheared ordinate as baseline. -/
def heights (s μ:F) : Setoid I where
  r e f := v (rawY s (P.q e)-rawY s (P.q f))≤(v μ)^2
  iseqv := ⟨fun e ↦ by simp,fun {i j} h ↦ (v.map_sub_swap ..).trans_le h,
    fun {i j k} h h' ↦ (ultra v _ _ _).trans (max_le h h')⟩

theorem same_height {E:Finset I} {s o μ:F} (S:Scale v P E o s μ) {e f:I} (he:e∈E) (hf:f∈E)
    (hb:Hit (P.pb (P.b e)) (P.q e)) (hc:Hit (P.pc (P.c e)) (P.q e))
    (hb':Hit (P.pb (P.b f)) (P.q f)) (hc':Hit (P.pc (P.c f)) (P.q f)) (hor:P.b e=P.b f ∨ P.c e=P.c f) :
    (heights v P s μ).r e f := by
  rcases hor with h|h
  · exact secant_height v true s o μ hb (h.symm ▸ hb') S.unit S.nonzero S.small (S.zbound e he) (S.zbound f hf) (S.bbound e he)
  · exact secant_height v false s o μ hc (h.symm ▸ hc') S.unit S.nonzero S.small (S.zbound e he) (S.zbound f hf) (S.cbound e he)

end Erdos104.ParabolicScale
