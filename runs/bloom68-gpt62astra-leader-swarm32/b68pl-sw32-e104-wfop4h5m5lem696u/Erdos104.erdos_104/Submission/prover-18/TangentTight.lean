import Submission.ParabolicFiber

/-! # Reanchoring a genuine tangent child in either polar orientation -/
namespace Erdos104.TangentTight
open Finset PolarIntersection StrictSpokes FixedSpokes MacroSlopes ShearWindows ShearDirections
open ParabolicScale ParabolicChart ParabolicFiber
variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v:Valuation F Γ)
variable (P:Family I A B C F)

/-- The last tangent child may be followed by arbitrarily many height
cuts, or a restriction to surviving witnesses. Every pairwise bound is
hereditary, including changes of the reference shear. -/
structure Tight (M:Finset I) (D:Γ) : Prop where
  z : ∀i∈M,∀j∈M,v (P.z i-P.z j)<D
  b : ∀i∈M,∀j∈M,v (P.bz i-P.bz j)<D
  c : ∀i∈M,∀j∈M,v (P.cz i-P.cz j)<D
  mix : ∀i∈M,∀j∈M,∀l∈M,v (P.cz i-(2*P.z l-P.bz j))<D
  yB : ∀i∈M,∀j∈M,∀l∈M,v (rawY (P.bz i) (P.q j)-rawY (P.bz i) (P.q l))<D^2
  yC : ∀i∈M,∀j∈M,∀l∈M,v (rawY (P.cz i) (P.q j)-rawY (P.cz i) (P.q l))<D^2

lemma Tight.mono {S T:Finset I} {D:Γ} (h:Tight v P S D) (m:T⊆S) : Tight v P T D :=
  ⟨fun _ i _ j ↦ h.z _ (m i) _ (m j),fun _ i _ j ↦ h.b _ (m i) _ (m j),fun _ i _ j ↦ h.c _ (m i) _ (m j),
   fun _ i _ j _ l ↦ h.mix _ (m i) _ (m j) _ (m l),fun _ i _ j _ l ↦ h.yB _ (m i) _ (m j) _ (m l),
   fun _ i _ j _ l ↦ h.yC _ (m i) _ (m j) _ (m l)⟩

lemma Tight.flip {S:Finset I} {D:Γ} (h:Tight v P S D) : Tight v P.flip S D := by
  refine ⟨h.z,h.c,h.b,?_,h.yC,h.yB⟩
  intro i hi j hj l hl
  have hm := h.mix j hj i hi l hl
  change v (P.bz i-(2*P.z l-P.cz j))<D
  convert hm using 2; ring

lemma tangent_cross (s o μ:F) {z b c:F} (hm:μ≠0) (hx:v (z-o)≤v μ) (hb:v (offset true s o b)≤v μ) (hc:v (offset false s o c)≤v μ)
    (tan:uval v true s o μ b+uval v false s o μ c=2*xval v o μ z) : v (c-(2*z-b))<v μ := by
  let A:v.integer := ⟨X o μ z,scale_one v hm hx⟩
  let B:v.integer := ⟨U true s o μ b,scale_one v hm hb⟩
  let C:v.integer := ⟨U false s o μ c,scale_one v hm hc⟩
  let ρ := IsLocalRing.residue v.integer
  have heq : ρ (B+C-2*A)=0 := by
    change red v (B:F)+red v (C:F)=2*red v (A:F) at tan
    rw [red_lift v B,red_lift v C,red_lift v A] at tan
    rw [map_sub,map_add,map_mul,map_ofNat]; exact sub_eq_zero.mpr tan
  have hraw := (res_zero_iff v).mp heq
  have eqr : ((B+C-2*A:v.integer):F)=(c-(2*z-b))/μ := by
    change v.integer.subtype (B+C-2*A)=_
    rw [map_sub,map_add,map_mul,map_ofNat]; change (b-s)/μ+(c-(2*o-s))/μ-2*((z-o)/μ)=_
    ring
  rwa [eqr,v.map_div,div_lt_one₀ (v.pos_iff.mpr hm)] at hraw

lemma hit_graph (z w x:F) (hne:z≠x) : Hit (z,w) (x,PolarSecant.graph z w x) := by
  change (z-x)*(w-(w-(z-x)⁻¹))=1
  rw [sub_sub_cancel,mul_inv_cancel₀ (sub_ne_zero.mpr hne)]

/-- Changing the shear pole to ANY eligible plus or minus site preserves
the last subcell's strict parabolic height accuracy. -/
lemma transfer_height (t:Bool) (s o μ z:F) {p q:F×F} (hm:μ≠0) (hm':v μ<1) (hs:v (s-o)=1)
    (hp:v (p.1-o)≤v μ) (hq:v (q.1-o)≤v μ) (hz:v (offset t s o z)≤v μ)
    (hxe:xval v o μ p.1=xval v o μ q.1) (hye:v (rawY s p-rawY s q)<(v μ)^2) : v (rawY z p-rawY z q)<(v μ)^2 := by
  let d : F×F := (z,0)
  let point (t:F×F) : F×F := (t.1,PolarSecant.graph z 0 t.1)
  have unit : v (z-o)=1 := by
    cases t
    · have hneg : v ((2*o-s)-o)=1 := by rw [show (2*o-s)-o= -(s-o) by ring,v.map_neg,hs]
      exact SameProfile.pole_unit v hneg (hz.trans_lt hm')
    · exact SameProfile.pole_unit v hs (hz.trans_lt hm')
  have hne (t:F×F) (ht:v (t.1-o)≤v μ) : z≠t.1 := by
    have hunit := (shell v z o t.1 (by rw [v.map_sub_swap o t.1,unit]; exact ht.trans_lt hm')).trans unit
    exact sub_ne_zero.mp (v.pos_iff.mp (zero_lt_one.trans_eq hunit.symm))
  obtain ⟨g,hg,-⟩ := secant v t s o μ (hit_graph z 0 _ (hne p hp)) (hit_graph z 0 _ (hne q hq)) hs hm hm' hp hq hz
  have hu := (red_eq_iff v (scale_one v hm hp) (scale_one v hm hq)).mp hxe
  have HV : v (rawY s (point p)-rawY s (point q))<(v μ)^2 := by
    rw [hg,v.map_mul,v.map_pow,v.map_mul]
    have hf : v (X o μ p.1-X o μ q.1)*v (g:F)<1 := (mul_le_mul' le_rfl ((v.mem_integer_iff _).mp g.2)).trans_eq (mul_one _) |>.trans_lt hu
    exact (mul_lt_mul_of_pos_left hf (pow_pos (v.pos_iff.mpr hm) 2)).trans_eq (mul_one _)
  have eqr : rawY z p-rawY z q=(rawY s p-rawY s q)-(rawY s (point p)-rawY s (point q)) := by dsimp [rawY,wr,point]; ring
  rw [eqr]
  have dh := ultra v (rawY s p-rawY s q) 0 (rawY s (point p)-rawY s (point q))
  rw [sub_zero,zero_sub,v.map_neg] at dh
  exact dh.trans_lt (max_lt hye HV)

variable {s o μ γ:F} {E:Finset I}

theorem child (D:Chart v P E o s γ μ) (t:I) (tan:Tangent v P s o μ t) : Tight v P (cell v P s o γ μ E t) (v μ) := by
  let M := cell v P s o γ μ E t
  have mem {i} (hi:i∈M) := (mem_cell v P).mp hi
  have same {i j} (hi:i∈M) (hj:j∈M) := (mem hi).2.trans v P ((mem hj).2.symm v P)
  have xs {i j} (hi:i∈M) (hj:j∈M) := (close_tag v D.sz.nonzero (D.sz.zbound i (mem hi).1) (D.sz.zbound j (mem hj).1)).mp (same hi hj).1
  have ys {i j} (hi:i∈M) (hj:j∈M) := (same_y v D.sz.nonzero (D.hts.bound i (mem hi).1) (D.hts.bound j (mem hj).1)).mp (same hi hj).2.1
  refine ⟨fun i hi j hj ↦ xs hi hj,fun i hi j hj ↦ (bz_tag v P D.sz (mem hi).1 (mem hj).1).mp (same hi hj).2.2.1,
    fun i hi j hj ↦ (cz_tag v P D.sz (mem hi).1 (mem hj).1).mp (same hi hj).2.2.2,?_,?_,?_⟩
  · intro i hi j hj l hl
    apply tangent_cross v s o μ D.sz.nonzero (D.sz.zbound l (mem hl).1) (D.sz.bbound j (mem hj).1) (D.sz.cbound i (mem hi).1)
    change bt v P s o μ j+ct v P s o μ i=2*xt v P o μ l
    rw [(mem hj).2.2.2.1,(mem hi).2.2.2.2,(mem hl).2.1]; exact tan
  · intro i hi j hj l hl; exact transfer_height v true s o μ (P.bz i) D.sz.nonzero D.sz.small D.sz.unit (D.sz.zbound _ (mem hj).1)
      (D.sz.zbound _ (mem hl).1) (D.sz.bbound _ (mem hi).1) (same hj hl).1 (ys hj hl)
  · intro i hi j hj l hl; exact transfer_height v false s o μ (P.cz i) D.sz.nonzero D.sz.small D.sz.unit (D.sz.zbound _ (mem hj).1)
      (D.sz.zbound _ (mem hl).1) (D.sz.cbound _ (mem hi).1) (same hj hl).1 (ys hj hl)

/-- A new scale sampled in any descendant is strictly smaller than the
last tangent scale; the same fact prevents the first chart's tangent
child from ever containing its entire parent. -/
lemma below {E:Finset I} {t:I} {D:Γ} {μ:F} (T:Tight v P E D) (ht:t∈E)
    (reaches:∃i∈E,v (P.z i-P.z t)=v μ ∨ v (offset true (P.bz t) (P.z t) (P.bz i))=v μ ∨
       v (offset false (P.bz t) (P.z t) (P.cz i))=v μ) : v μ<D := by
  obtain ⟨i,hi,h|h|h⟩ := reaches
  exacts [(h.symm.trans_lt (T.z _ hi _ ht)),(h.symm.trans_lt (T.b _ hi _ ht)),(h.symm.trans_lt (T.mix _ hi _ ht _ ht))]

end Erdos104.TangentTight
