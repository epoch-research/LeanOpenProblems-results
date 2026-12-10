import Submission.TangentTight

/-! # A single abscissa position of an opposite-pole parabolic chart -/
namespace Erdos104.ParabolicTransverse
open Finset PolarIntersection StrictSpokes FixedSpokes MacroSlopes ShearWindows ShearDirections
open ParabolicScale ParabolicChart ParabolicFiber
variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v:Valuation F Γ)
variable (P:Family I A B C F)

noncomputable def tilt (t:Bool) (s o μ z:F) (χ:Residue v) : Residue v :=
  PolarSecant.slope t (red v (s-o)) (uval v t s o μ z) χ χ

lemma line_star (t:Bool) (s o μ:F) (χ:Residue v) {p q d:F×F} (hp:Hit d p) (hq:Hit d q) (hne:p≠q)
    (hm:μ≠0) (hm':v μ<1) (hs:v (s-o)=1) (xp:v (p.1-o)≤v μ) (xq:v (q.1-o)≤v μ) (hd:v (offset t s o d.1)≤v μ)
    (xeq:xval v o μ p.1=χ) (xeq':xval v o μ q.1=χ) :
    let L := lift v (tilt v t s o μ d.1 χ)
    v (((zoom s 0 μ p).2-(zoom s 0 μ q).2)-(L:F)*(p.1-q.1))<v (p.1-q.1) := by
  dsimp only
  obtain ⟨g,hg,hr⟩ := secant v t s o μ hp hq hs hm hm' xp xq hd
  let L := lift v (tilt v t s o μ d.1 χ)
  have hres : IsLocalRing.residue v.integer g=tilt v t s o μ d.1 χ := by
    change _=PolarSecant.slope t _ _ (xval v o μ p.1) (xval v o μ q.1) at hr; rwa [xeq,xeq'] at hr
  have he : (zoom s 0 μ p).2-(zoom s 0 μ q).2=(g:F)*(p.1-q.1) := by
    change rawY s p/μ-rawY s q/μ=_; rw [←sub_div,hg]; dsimp only [X]; field_simp; ring
  have hg₁ := (red_eq_iff v g.2 L.2).mp ((red_lift v g).trans (hres.trans (lift_red v _).symm))
  rw [he,←sub_mul,v.map_mul]; exact (mul_lt_mul_of_pos_right hg₁ (v.pos_iff.mpr (sub_ne_zero.mpr (hit_coords_ne v hp hq hne).1))).trans_eq (one_mul _)

/-- Only one X is needed, not a common leading height. Follows from actual
circle secants, not just the limiting polynomial score coincidence. -/
theorem point [NeZero (2:Residue v)] {E M:Finset I} {o s γ μ r o₀ w₀:F} (D:Chart v P E o s γ μ)
    (incl:M⊆E) (h:∀e∈M,Opp v P r o₀ w₀ e) (qinj:Set.InjOn P.q (M:Set I)) (χ:Residue v)
    (fixed:∀e∈M,xt v P o μ e=χ) (nonTan:∀e∈M,¬Tangent v P s o μ e) : Transverse v M P.a P.b P.c := by
  let S := D.sz
  let x e := zoom s 0 μ (P.q e)
  let L t (p:F×F) := lift v (tilt v t s o μ p.1 χ)
  have ne {e f:I} (he:e∈M) (hf:f∈M) (hne:e≠f) := fun ez ↦ hne (qinj he hf ez)
  have zx {e} (he:e∈M) := (S.zbound e (incl he)).trans_lt S.small
  refine ⟨x,L true ∘ P.pb,L false ∘ P.pc,(zoom_inj S.nonzero).injOn.comp qinj (fun _ _ ↦ Set.mem_univ _),?_,?_,?_,?_⟩
  · intro e he f hf hne ha
    exact zoom_vertical v s 0 o μ (h e he).ha (ha.symm ▸ (h f hf).ha) (ne he hf hne) S.nonzero S.small.le S.unit (zx he) (zx hf) (h e he).ra (ha.symm ▸ (h f hf).ra)
  · intro e he f hf hne hb
    exact line_star v true s o μ χ (h e he).hb (hb.symm ▸ (h f hf).hb) (ne he hf hne) S.nonzero S.small S.unit
      (S.zbound e (incl he)) (S.zbound f (incl hf)) (S.bbound e (incl he)) (fixed _ he) (fixed _ hf)
  · intro e he f hf hne hc
    exact line_star v false s o μ χ (h e he).hc (hc.symm ▸ (h f hf).hc) (ne he hf hne) S.nonzero S.small S.unit
      (S.zbound e (incl he)) (S.zbound f (incl hf)) (S.cbound e (incl he)) (fixed _ he) (fixed _ hf)
  · intro e he
    simp only [Function.comp_apply,L,←red_lift v,lift_red]
    have hr : red v (s-o)≠0 := fun hz ↦ ((red_zero_iff v S.unit.le).mp hz).ne S.unit
    intro eq; apply nonTan e he
    change bt v P s o μ e+ct v P s o μ e=2*xt v P o μ e
    rw [fixed e he]; exact (PolarSecant.tangent_tags hr).mp eq

end Erdos104.ParabolicTransverse
