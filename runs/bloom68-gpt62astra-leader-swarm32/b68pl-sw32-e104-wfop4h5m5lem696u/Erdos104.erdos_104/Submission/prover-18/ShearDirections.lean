import Submission.SamePivot

/-! # Fixed-displacement finite star directions after rectification

The pole displacement fixes the shear scaling, even when much smaller
than the full diameter of the center abscissas. Slopes are unary and
valid down to every subsequent scale; no global ordinate ball is needed. -/
namespace Erdos104.ShearDirections
open Finset PolarIntersection StrictSpokes FixedSpokes MacroSlopes ShearWindows
variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

lemma red_zero : red v (0:F)=0 := by simpa using red_lift v (0:v.integer)
lemma red_zero_iff {t:F} (ht:v t≤1) : red v t=0 ↔ v t<1 := by
  simpa only [sub_zero,red_zero] using (red_eq_iff v ht (show v (0:F)≤1 by simp))
lemma res_zero_iff {t:v.integer} : IsLocalRing.residue v.integer t=0 ↔ v (t:F)<1 := by
  rw [←red_lift v,red_zero_iff v t.2]

def zoom (s h μ:F) (p:F×F) : F×F := (p.1,wr (PolarSecant.graph s h) p/μ)

lemma zoom_inj {s h μ:F} (hm:μ≠0) : Function.Injective (zoom s h μ) := by
  intro p q he
  have hx := congrArg Prod.fst he
  have hw := congrArg Prod.snd he
  change p.1=q.1 at hx
  change (p.2-_)/μ=(q.2-_)/μ at hw
  rw [hx,div_left_inj' hm] at hw
  exact Prod.ext hx (sub_left_inj.mp hw)

/-- One common slope scale for all same-sign branches. -/
noncomputable def coeff (s o μ z:F) : Residue v :=
  2/(red v (s-o))^3 * red v ((z-s)/μ)

lemma coeff_ne [NeZero (2:Residue v)] {s o μ z t:F} (hs:v (s-o)=1) (hm:μ≠0)
    (hz:v (z-s)≤v μ) (ht:v (t-s)≤v μ) (hzt:v (z-t)=v μ) :
    coeff v s o μ z≠coeff v s o μ t := by
  have hr : red v (s-o)≠0 := fun h ↦ ((red_zero_iff v hs.le).mp h).ne hs
  have hμ := v.pos_iff.mpr hm
  have hz' : v ((z-s)/μ)≤1 := by rw [v.map_div]; exact (div_le_one₀ hμ).mpr hz
  have ht' : v ((t-s)/μ)≤1 := by rw [v.map_div]; exact (div_le_one₀ hμ).mpr ht
  intro he
  have hh := (red_eq_iff v hz' ht').mp (mul_left_cancel₀ (div_ne_zero (NeZero.ne (2:Residue v)) (pow_ne_zero _ hr)) he)
  rw [←sub_div,sub_sub_sub_cancel_right,v.map_div,hzt,div_self hμ.ne'] at hh
  exact hh.false

lemma wr_as_shear (s h:F) {d p:F×F} (hp:Hit d p) :
    wr (PolarSecant.graph s h) p=PolarSecant.shear d.1 d.2 s h p.1 := by
  unfold wr; rw [(FixedSpokes.eq_score hp).2]; rfl

/-- On a same-sign pole, every star secant in the height-scaled chart reduces
 to the *same* unary slope, which can be zero for a flatter pole. -/
theorem zoom_coefficient (s h o μ:F) {d p q:F×F} (hp:Hit d p) (hq:Hit d q)
    (hs:v (s-o)=1) (hm:μ≠0) (hm':v μ<1) (hp':v (p.1-o)<1) (hq':v (q.1-o)<1)
    (hd:v (d.1-s)≤v μ) :
    ∃u:v.integer, (zoom s h μ p).2-(zoom s h μ q).2=(u:F)*(p.1-q.1) ∧
        IsLocalRing.residue v.integer u=coeff v s o μ d.1 := by
  let S:v.integer := ⟨s-o,hs.le⟩
  let M:v.integer := ⟨μ,hm'.le⟩
  let x:v.integer := ⟨p.1-o,hp'.le⟩
  let y:v.integer := ⟨q.1-o,hq'.le⟩
  let U:v.integer := ⟨(d.1-s)/μ,by
    apply (v.mem_integer_iff _).mpr; rw [v.map_div]; exact (div_le_one₀ (v.pos_iff.mpr hm)).mpr hd⟩
  let ρ := IsLocalRing.residue v.integer
  let ι := v.integer.subtype
  have xr : ρ x=0 := (res_zero_iff v).mpr hp'
  have yr : ρ y=0 := (res_zero_iff v).mpr hq'
  have hn : ρ S - ρ x≠0 := by
    rw [xr,sub_zero]; intro he; exact ((res_zero_iff v).mp he).ne hs
  obtain ⟨u,hu,hu'⟩ := PolarSecant.same_profile_secant ρ ι S M U x y d.2 h ((res_zero_iff v).mpr hm') (yr.trans xr.symm) hn
  have eqs : ι (S+M*U)=d.1-o := by change s-o+μ*((d.1-s)/μ)=d.1-o; field_simp; ring
  have eqg (p:F×F) : PolarSecant.shear (d.1-o) d.2 (s-o) h (p.1-o)=PolarSecant.shear d.1 d.2 s h p.1 := by
    simp only [PolarSecant.shear,PolarSecant.graph,sub_sub_sub_cancel_right]
  rw [eqs] at hu
  change PolarSecant.shear (d.1-o) d.2 (s-o) h (p.1-o)-PolarSecant.shear (d.1-o) d.2 (s-o) h (q.1-o)=
    ((p.1-o-(q.1-o))*μ)*(u:F) at hu
  rw [eqg,eqg,sub_sub_sub_cancel_right] at hu
  refine ⟨u,?_,?_⟩
  · change wr _ p/μ-wr _ q/μ=_
    rw [←sub_div,wr_as_shear _ _ hp,wr_as_shear _ _ hq,hu]
    field_simp
  · change ρ u=2/(red v (S:F))^3 * red v (U:F)
    rw [red_lift v S,red_lift v U]
    rw [xr,sub_zero] at hu'
    exact hu'

/-- A line-like secant, with an actual integral slope lift and a strict
first-difference error. This stronger right side avoids any diameter choices. -/
def LineStar (x:I→F×F) (M:Finset I) (b:I→B) (t:B→v.integer) : Prop :=
  ∀e∈M, ∀f∈M, e≠f → b e=b f →
    v (((x e).2-(x f).2)-(t (b e):F)*((x e).1-(x f).1)) < v ((x e).1-(x f).1)

def VerticalStar (x:I→F×F) (M:Finset I) (a:I→A) : Prop :=
  ∀e∈M,∀f∈M,e≠f → a e=a f → v ((x e).1-(x f).1)<v ((x e).2-(x f).2)

/-- Actual pairwise-transverse atlas input, without a supplied residue tree. -/
def Transverse (M:Finset I) (a:I→A) (b:I→B) (c:I→C) : Prop :=
  ∃x:I→F×F, ∃u:B→v.integer,∃w:C→v.integer, Set.InjOn x (M:Set I) ∧
    VerticalStar v x M a ∧ LineStar v x M b u ∧ LineStar v x M c w ∧
    ∀e∈M,IsLocalRing.residue v.integer (u (b e))≠IsLocalRing.residue v.integer (w (c e))

theorem Transverse.swap {M:Finset I} {a:I→A} {b:I→B} {c:I→C} (H:Transverse v M a b c) : Transverse v M a c b := by
  obtain ⟨x,u,w,inj,vert,sb,sc,ne⟩ := H
  exact ⟨x,w,u,inj,vert,sc,sb,fun e he ↦ (ne e he).symm⟩

/-- All abscissas may be raw field values. A sheared and up-scaled
ordinate preserves the strict verticality of the minority role. -/
theorem zoom_vertical (s h o μ:F) {d p q:F×F} (hp:Hit d p) (hq:Hit d q) (hne:p≠q)
    (hm:μ≠0) (hm':v μ≤1) (hs:v (s-o)=1) (hp':v (p.1-o)<1) (hq':v (q.1-o)<1)
    (sp:radius v d p<1) (sq:radius v d q<1) :
    v (p.1-q.1) < v ((zoom s h μ p).2-(zoom s h μ q).2) := by
  have small := MacroSlopes.vertical v hp hq hne sp sq
  have href := graph_unit v s h o p.1 q.1 hs le_rfl hp' hq'
  change v (p.1-q.1)<v (wr _ p/μ-wr _ q/μ)
  rw [←sub_div,v.map_div]
  apply (lt_div_iff₀ (v.pos_iff.mpr hm)).mpr
  have hv : wr (PolarSecant.graph s h) p-wr (PolarSecant.graph s h) q=(p.2-q.2)-(PolarSecant.graph s h p.1-PolarSecant.graph s h q.1) := by unfold wr; ring
  rw [hv,v.map_sub_eq_of_lt_left (href.trans_lt small)]
  exact ((mul_le_mul' (le_refl _) hm').trans_eq (mul_one _)).trans_lt small

theorem zoom_line (s h o μ:F) {d p q:F×F} (hp:Hit d p) (hq:Hit d q) (hne:p≠q)
    (hs:v (s-o)=1) (hm:μ≠0) (hm':v μ<1) (hp':v (p.1-o)<1) (hq':v (q.1-o)<1) (hd:v (d.1-s)≤v μ) :
    let t := lift v (coeff v s o μ d.1)
    v (((zoom s h μ p).2-(zoom s h μ q).2)-(t:F)*(p.1-q.1))<v (p.1-q.1) := by
  dsimp only
  obtain ⟨g,hg,hr⟩ := zoom_coefficient v s h o μ hp hq hs hm hm' hp' hq' hd
  have hn := v.pos_iff.mpr (sub_ne_zero.mpr (hit_coords_ne v hp hq hne).1)
  let t := lift v (coeff v s o μ d.1)
  have h : v ((g:F)-(t:F))<1 := (red_eq_iff v g.2 t.2).mp ((red_lift v g).trans (hr.trans (lift_red v _).symm))
  rw [hg,←sub_mul,v.map_mul]; exact (mul_lt_mul_of_pos_right h hn).trans_eq (one_mul _)

/-- Both marked poles in the same disjoint leading shells, after the
single pivot choice. Includes the strict displacement case once its bigger
magnitude is fixed. -/
theorem pair [NeZero (2:Residue v)] (M:Finset I) (a:I→A) (b:I→B) (c:I→C)
    (pa:A→F×F) (pb:B→F×F) (pc:C→F×F) (q:I→F×F) (s h o μ:F)
    (hs:v (s-o)=1) (hm:μ≠0) (hm':v μ<1) (inj:Set.InjOn q (M:Set I))
    (marks:∀e∈M,Hit (pa (a e)) (q e) ∧ Hit (pb (b e)) (q e) ∧ Hit (pc (c e)) (q e) ∧
      radius v (pa (a e)) (q e)<1 ∧ v ((q e).1-o)<1 ∧
      v ((pb (b e)).1-s)≤v μ ∧ v ((pc (c e)).1-s)≤v μ ∧ v ((pb (b e)).1-(pc (c e)).1)=v μ) :
    Transverse v M a b c := by
  classical
  let x e := zoom s h μ (q e)
  let SL (z:F×F) := lift v (coeff v s o μ z.1)
  have ne {e f} (he:e∈M) (hf:f∈M) (hne:e≠f) := fun h ↦ hne (inj he hf h)
  refine ⟨x,SL ∘ pb,SL ∘ pc,(zoom_inj hm).injOn.comp inj (fun _ _ ↦ Set.mem_univ _),?_,?_,?_,?_⟩
  · intro e he f hf hne hab; obtain ⟨ha,-,-,hv,hx,-⟩ := marks e he
    obtain ⟨ha',-,-,hv',hx',-⟩ := marks f hf
    rw [←hab] at ha' hv'; exact zoom_vertical v s h o μ ha ha' (ne he hf hne) hm hm'.le hs hx hx' hv hv'
  · intro e he f hf hne hab; obtain ⟨-,hb,-,-,hx,hd,-⟩ := marks e he
    obtain ⟨-,hb',-,-,hx',-⟩ := marks f hf
    exact zoom_line v s h o μ hb (hab.symm ▸ hb') (ne he hf hne) hs hm hm' hx hx' hd
  · intro e he f hf hne hab; obtain ⟨-,-,hc,-,hx,-,hd,-⟩ := marks e he
    obtain ⟨-,-,hc',-,hx',-⟩ := marks f hf
    exact zoom_line v s h o μ hc (hab.symm ▸ hc') (ne he hf hne) hs hm hm' hx hx' hd
  · intro e he; obtain ⟨-,-,-,-,-,hb,hc,hbc⟩ := marks e he
    simpa only [Function.comp_apply,SL,←red_lift v,lift_red] using coeff_ne v hs hm hb hc hbc

/-- Mixed same/opposite flat poles. At fixed middle displacement the third
role has zero slope in the scaled sheared chart, uniformly across its stars. -/
theorem prepared [NeZero (2:Residue v)] (M:Finset I) (a:I→A) (b:I→B) (c:I→C)
    (pa:A→F×F) (pb:B→F×F) (pc:C→F×F) (q:I→F×F) (s h o y μ:F) (D:Γ)
    (hd:D≤1) (hs:v (s-o)=1) (hm:μ≠0) (hm':v μ<1) (inj:Set.InjOn q (M:Set I))
    (marks:∀e∈M,Mark v s h o y D (pa (a e)) (pb (b e)) (pc (c e)) (q e))
    (level:∀e∈M,v ((pb (b e)).1-s)=v μ) : Transverse v M a b c := by
  classical
  let x e := zoom s h μ (q e)
  let SL (z:F×F) := lift v (coeff v s o μ z.1)
  have ne {e f} (he:e∈M) (hf:f∈M) (hne:e≠f) := fun h ↦ hne (inj he hf h)
  refine ⟨x,SL ∘ pb,fun _ ↦ 0,(zoom_inj hm).injOn.comp inj (fun _ _ ↦ Set.mem_univ _),?_,?_,?_,?_⟩
  · intro e he f hf hne hab
    have me := marks e he; have mf := marks f hf
    exact zoom_vertical v s h o μ me.hitA (hab.symm ▸ mf.hitA) (ne he hf hne) hm hm'.le hs (me.centerX.trans_le hd)
      (mf.centerX.trans_le hd) me.smallA (hab.symm ▸ mf.smallA)
  · intro e he f hf hne hab
    have me := marks e he; have mf := marks f hf
    exact zoom_line v s h o μ me.hitB (hab.symm ▸ mf.hitB) (ne he hf hne) hs hm hm' (me.centerX.trans_le hd)
      (mf.centerX.trans_le hd) (level _ he).le
  · intro e he f hf hne hab
    have me := marks e he; have mf := marks f hf
    obtain ⟨R,hr,hv⟩ := flat_shear v s h o me.hitC (hab.symm ▸ mf.hitC) hd hs me.unitC me.centerX mf.centerX me.flatC
    have hpos := v.pos_iff.mpr (sub_ne_zero.mpr (hit_coords_ne v me.hitC (hab.symm ▸ mf.hitC) (ne he hf hne)).1)
    change v ((wr _ (q e)/μ-wr _ (q f)/μ)-(0:F)*_)<v _
    rw [zero_mul,sub_zero,←sub_div,v.map_div,hv]
    apply (div_lt_iff₀ (v.pos_iff.mpr hm)).mpr
    exact (mul_lt_mul_of_pos_right (hr.trans_eq (level _ he)) hpos).trans_eq (mul_comm ..)
  · intro e he
    change IsLocalRing.residue v.integer (lift v (coeff v s o μ _))≠_
    rw [←red_lift v,lift_red,map_zero]
    have hcoef := coeff_ne v hs hm (level e he).le (show v (s-s)≤v μ by simp) (level e he)
    simpa only [coeff,sub_self,zero_div,red_zero,mul_zero] using hcoef

end Erdos104.ShearDirections
