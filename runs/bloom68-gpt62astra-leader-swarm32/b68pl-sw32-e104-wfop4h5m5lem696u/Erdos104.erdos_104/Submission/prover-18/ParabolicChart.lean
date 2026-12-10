import Submission.ParabolicScale

/-! # Parabolic node charts and tangent-fiber refinements -/
namespace Erdos104.ParabolicChart
open Finset PolarIntersection StrictSpokes FixedSpokes MacroSlopes ShearWindows ShearDirections ParabolicScale
variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v:Valuation F Γ)
variable (P:Family I A B C F)

/-- A statistic constant on each active star is a total unary label on the
original roster. No degree restriction, works with singleton stars. -/
theorem owned {K T:Type*} [Nonempty T] (E:Finset I) (a:I→K) (f:I→T)
    (H:∀e∈E,∀j∈E,a e=a j → f e=f j) : ∃g:K→T,∀e∈E,g (a e)=f e := by
  classical
  let g (k:K) := if h : ∃e∈E,a e=k then f (Classical.choose h) else Classical.arbitrary _
  refine ⟨g,fun e he ↦ ?_⟩
  have h : ∃f∈E,a f=a e := ⟨e,he,rfl⟩
  dsimp only [g]; rw [dif_pos h]; exact H _ (Classical.choose_spec h).1 e he (Classical.choose_spec h).2

/-- If arbitrary heights do not fit together at this scale, their closed
height classes are a genuine unary B/C partition. -/
theorem height_labels {E:Finset I} {s o μ:F} (S:Scale v P E o s μ) (h0:E.Nonempty)
    (h:∀e∈E,Hit (P.pb (P.b e)) (P.q e) ∧ Hit (P.pc (P.c e)) (P.q e)) :
    ∃u:B→Quotient (heights v P s μ),∃w:C→Quotient (heights v P s μ),∀e∈E,
      u (P.b e)=Quotient.mk _ e ∧ w (P.c e)=Quotient.mk _ e := by
  classical
  letI : Nonempty (Quotient (heights v P s μ)) := ⟨Quotient.mk _ h0.choose⟩
  let t (e:I) := Quotient.mk (heights v P s μ) e
  have eq (e) (he:e∈E) (j) (hj:j∈E) (hc:P.b e=P.b j ∨ P.c e=P.c j) : t e=t j :=
    Quotient.sound (same_height v P S he hj (h e he).1 (h e he).2 (h j hj).1 (h j hj).2 hc)
  obtain ⟨u,hu⟩ := owned E P.b t (fun e he j hj hh ↦ eq e he j hj (Or.inl hh))
  obtain ⟨w,hw⟩ := owned E P.c t (fun e he j hj hh ↦ eq e he j hj (Or.inr hh))
  exact ⟨u,w,fun e he ↦ ⟨hu e he,hw e he⟩⟩

noncomputable def xval (o μ:F) (x:F) := red v (X o μ x)
noncomputable def uval (t:Bool) (s o μ z:F) := red v (U t s o μ z)
noncomputable def yval (s γ μ:F) (p:F×F) := red v (Y s γ μ p)

structure Heights (E:Finset I) (s γ μ:F) : Prop where
  bound : ∀e∈E,v (rawY s (P.q e)-γ)≤(v μ)^2

lemma heights_at {E:Finset I} {s μ:F} {e:I} (H:∀j∈E,(heights v P s μ).r j e) : Heights v P E s (rawY s (P.q e)) μ := ⟨H⟩

lemma close_tag {μ o x y:F} (hm:μ≠0) (hx:v (x-o)≤v μ) (hy:v (y-o)≤v μ) :
    xval v o μ x=xval v o μ y ↔ v (x-y)<v μ := by
  have hh := red_eq_iff v (scale_one v hm hx) (scale_one v hm hy)
  change _ ↔ v ((x-o)/μ-(y-o)/μ)<1 at hh
  rwa [←sub_div,sub_sub_sub_cancel_right,v.map_div,div_lt_one₀ (v.pos_iff.mpr hm)] at hh

lemma same_y {s γ μ:F} {p q:F×F} (hm:μ≠0) (hp:v (rawY s p-γ)≤(v μ)^2) (hq:v (rawY s q-γ)≤(v μ)^2) :
    yval v s γ μ p=yval v s γ μ q ↔ v (rawY s p-rawY s q)<(v μ)^2 := by
  simpa only [v.map_pow,xval,yval,X,Y] using close_tag v (o:=γ) (x:=rawY s p) (y:=rawY s q) (pow_ne_zero 2 hm) (by rwa [v.map_pow]) (by rwa [v.map_pow])

/-- The minority role owns the residue center abscissa, even after a
parabolic zoom. Only integrality and actual incidence were assumed. -/
theorem owner {μ o s γ:F} {a p q:F×F} (hm:μ≠0) (hm':v μ≤1) (hs:v (s-o)=1)
    (hp:Hit a p) (hq:Hit a q) (hp':radius v a p<1) (hq':radius v a q<1)
    (xp:v (p.1-o)≤v μ) (xq:v (q.1-o)≤v μ) (nμ:v μ<1)
    (yp:v (rawY s p-γ)≤(v μ)^2) (yq:v (rawY s q-γ)≤(v μ)^2) :
    xval v o μ p.1=xval v o μ q.1 := by
  apply (close_tag v hm xp xq).mpr
  by_cases eq:p=q
  · subst q; simpa using v.pos_iff.mpr hm
  have hw := raw_le v (PolarSecant.graph s 0) p q
  have href := graph_unit v s 0 o p.1 q.1 hs le_rfl (xp.trans_lt nμ) (xq.trans_lt nμ)
  have dy : (v μ)^2 ≤ v μ := by simpa only [pow_two,one_mul] using mul_le_mul' hm' (le_refl (v μ))
  exact (vertical v hp hq eq hp' hq').trans_le (hw.trans (max_le ((in_ball v yp yq).trans dy) (href.trans_le (in_ball v xp xq))))

lemma chart_diff {μ o s γ:F} {p q:F×F} (hm:μ≠0) {g:v.integer}
    (he:rawY s p-rawY s q=μ^2*((X o μ p.1-X o μ q.1)*(g:F))) :
    Y s γ μ p-Y s γ μ q=(X o μ p.1-X o μ q.1)*(g:F) := by
  rw [Y,Y,←sub_div,sub_sub_sub_cancel_right,he]; field_simp

lemma chart_diff_red {μ o s γ:F} {p q:F×F} (hm:μ≠0) {g:v.integer}
    (xp:v (p.1-o)≤v μ) (xq:v (q.1-o)≤v μ) (yp:v (rawY s p-γ)≤(v μ)^2) (yq:v (rawY s q-γ)≤(v μ)^2)
    (he:rawY s p-rawY s q=μ^2*((X o μ p.1-X o μ q.1)*(g:F))) :
    yval v s γ μ p-yval v s γ μ q=(xval v o μ p.1-xval v o μ q.1)*IsLocalRing.residue v.integer g := by
  let xp':v.integer := ⟨X o μ p.1,scale_one v hm xp⟩
  let xq':v.integer := ⟨X o μ q.1,scale_one v hm xq⟩
  let yp':v.integer := ⟨Y s γ μ p,scale_one v (pow_ne_zero 2 hm) (by rwa [v.map_pow])⟩
  let yq':v.integer := ⟨Y s γ μ q,scale_one v (pow_ne_zero 2 hm) (by rwa [v.map_pow])⟩
  have e : yp'-yq'=(xp'-xq')*g := Subtype.ext (chart_diff v hm he)
  change red v (yp':F)-red v (yq':F)=(red v (xp':F)-red v (xq':F))*_
  rw [red_lift v yp',red_lift v yq',red_lift v xp',red_lift v xq',←map_sub,←map_sub,←map_mul,e]

lemma intercept (t:Bool) (s o γ μ:F) {d p q:F×F} (hp:Hit d p) (hq:Hit d q) (hm:μ≠0) (hm':v μ<1) (hs:v (s-o)=1)
    (xp:v (p.1-o)≤v μ) (xq:v (q.1-o)≤v μ) (hd:v (offset t s o d.1)≤v μ)
    (yp:v (rawY s p-γ)≤(v μ)^2) (yq:v (rawY s q-γ)≤(v μ)^2) :
    let k := red v (s-o); let u := uval v t s o μ d.1
    yval v s γ μ p-PolarSecant.score t 0 k u (xval v o μ p.1)=yval v s γ μ q-PolarSecant.score t 0 k u (xval v o μ q.1) := by
  obtain ⟨g,hg,hr⟩ := secant v t s o μ hp hq hs hm hm' xp xq hd
  have h := chart_diff_red v hm xp xq yp yq hg
  change _=PolarSecant.slope _ _ _ (xval v o μ p.1) (xval v o μ q.1) at hr
  rw [hr,←PolarSecant.score_sub t 0] at h
  exact sub_eq_sub_iff_sub_eq_sub.mpr h

structure Chart (E:Finset I) (o s γ μ:F) where
  sz : Scale v P E o s μ
  hts : Heights v P E s γ μ
  ξ : A→Residue v
  hb : B→Residue v
  hc : C→Residue v
  owns : ∀e∈E,ξ (P.a e)=xval v o μ (P.z e)
  line : ∀e∈E,yval v s γ μ (P.q e)=PolarSecant.score true (hb (P.b e)) (red v (s-o)) (uval v true s o μ (P.bz e)) (xval v o μ (P.z e))
  quad : ∀e∈E,yval v s γ μ (P.q e)=PolarSecant.score false (hc (P.c e)) (red v (s-o)) (uval v false s o μ (P.cz e)) (xval v o μ (P.z e))

theorem chart (E:Finset I) (o s γ μ r o₀ y₀:F) (S:Scale v P E o s μ) (H:Heights v P E s γ μ)
    (h:∀e∈E,Opp v P r o₀ y₀ e) : Nonempty (Chart v P E o s γ μ) := by
  let x e := xval v o μ (P.z e)
  let y e := yval v s γ μ (P.q e)
  let r' := red v (s-o)
  let b e := uval v true s o μ (P.bz e)
  let c e := uval v false s o μ (P.cz e)
  obtain ⟨ξ,hξ⟩ := owned E P.a x (fun e he f hf hab ↦ owner v S.nonzero S.small.le S.unit (h e he).ha (hab.symm ▸ (h f hf).ha) (h e he).ra (hab.symm ▸ (h f hf).ra) (S.zbound e he) (S.zbound f hf) S.small (H.bound e he) (H.bound f hf))
  let B0 e := PolarSecant.score true 0 r' (b e) (x e)
  let C0 e := PolarSecant.score false 0 r' (c e) (x e)
  have hh {e f:I} (he:e∈E) (hf:f∈E) (hb:P.b e=P.b f) : y e-B0 e=y f-B0 f := by
    have m := intercept v true s o γ μ (h e he).hb (hb.symm ▸ (h f hf).hb) S.nonzero S.small S.unit (S.zbound e he) (S.zbound f hf) (S.bbound e he) (H.bound e he) (H.bound f hf)
    simpa only [y,B0,b,x,r',Family.bz,Family.z,←hb] using m
  have hh' {e f:I} (he:e∈E) (hf:f∈E) (hc:P.c e=P.c f) : y e-C0 e=y f-C0 f := by
    have m := intercept v false s o γ μ (h e he).hc (hc.symm ▸ (h f hf).hc) S.nonzero S.small S.unit (S.zbound e he) (S.zbound f hf) (S.cbound e he) (H.bound e he) (H.bound f hf)
    simpa only [y,C0,c,x,r',Family.cz,Family.z,←hc] using m
  obtain ⟨hb,Hb⟩ := owned E P.b (fun e ↦ y e-B0 e) (fun _ he _ hf h ↦ hh he hf h)
  obtain ⟨hc,Hc⟩ := owned E P.c (fun e ↦ y e-C0 e) (fun _ he _ hf h ↦ hh' he hf h)
  refine ⟨⟨S,H,ξ,hb,hc,hξ,?_,?_⟩⟩
  · intro e he; rw [Hb e he]; simp [y,B0,x,b,r',PolarSecant.score]
  · intro e he; rw [Hc e he]; simp [y,C0,x,c,r',PolarSecant.score]

end Erdos104.ParabolicChart
