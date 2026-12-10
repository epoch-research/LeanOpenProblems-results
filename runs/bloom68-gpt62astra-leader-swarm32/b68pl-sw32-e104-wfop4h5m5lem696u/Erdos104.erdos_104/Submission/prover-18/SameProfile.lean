import Submission.PreparedAlternative

/-! # Coincident singular polar profiles

No upper bound on the depth of pole coincidence is used. A single pivot
and ordinate shear give an additive or a transverse finite subframework. -/
namespace Erdos104.SameProfile
open Finset StarLock StrictSpokes PolarIntersection ShearWindows MacroSlopes FixedSpokes
open SamePivot PreparedAlternative ShearDirections
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v:Valuation F Γ)

/-- Polar marks with one coarse true center position and two finite poles
belonging to the same residue class. An ordinate profile assumption about
those poles is unnecessary. -/
structure Macro (r o y:F) (a b c p:F×F) : Prop where
  ha : Hit a p
  hb : Hit b p
  hc : Hit c p
  small : radius v a p<1
  xnear : v (p.1-o)<1
  ynear : v (p.2-y)<1
  bnear : v (b.1-r)<1
  cnear : v (c.1-r)<1
  distinct : b≠c

lemma Macro.swap {r o y:F} {a b c p:F×F} (h:Macro v r o y a b c p) : Macro v r o y a c b p :=
  ⟨h.ha,h.hc,h.hb,h.small,h.xnear,h.ynear,h.cnear,h.bnear,h.distinct.symm⟩

lemma Macro.poles {r o y:F} {a b c p:F×F} (h:Macro v r o y a b c p) : b.1≠c.1 :=
  (hit_coords_ne v (hit_symm h.hb) (hit_symm h.hc) h.distinct).1

lemma val_two [NeZero (2:Residue v)] : v (2:F)=1 := by
  let t : v.integer := 2
  have ht : (t:F)=(2:F) := map_ofNat v.integer.subtype 2
  have hle := (v.mem_integer_iff _).mp t.2
  apply (ht ▸ hle).antisymm
  by_contra! h
  have := (res_zero_iff v (t:=t)).mpr (ht ▸ h)
  exact NeZero.ne (2:Residue v) (by simpa only [t,map_ofNat] using this)

lemma pole_unit {r s o:F} (hr:v (r-o)=1) (hs:v (s-r)<1) : v (s-o)=1 :=
  (v.map_sub_swap ..).trans ((shell v o r s (by rwa [v.map_sub_swap r s,v.map_sub_swap o r,hr])).trans ((v.map_sub_swap ..).trans hr))

lemma bias [NeZero (2:Residue v)] {r s o z:F} (hr:v (r-o)=1) (hs:v (s-r)<1) (hz:v (z-r)<1) : v (z+s-2*o)=1 := by
  have hp : v (z+s-2*r)<1 := by
    rw [show z+s-2*r=(z-r)+(s-r) by ring]; exact (map_add_le_max v _ _).trans_lt (max_lt hz hs)
  have hu : v (2*(r-o))=1 := by rw [v.map_mul,val_two,hr,one_mul]
  rw [show z+s-2*o=(2*(r-o))-(0-(z+s-2*r)) by ring]
  exact (v.map_sub_eq_of_lt_left (by simpa only [zero_sub,v.map_neg,hu] using hp)).trans hu

lemma Macro.mark [NeZero (2:Residue v)] {r s o y:F} {a b c p:F×F} (h:Macro v r o y a b c p)
    (hu:v (r-o)=1) (hs:v (s-r)<1) (strict:v (c.1-s)<v (b.1-s)) :
    Mark v s 0 o (y-PolarSecant.graph s 0 o) 1 a b c p := by
  refine ⟨h.ha,h.hb,h.hc,h.small,pole_unit v hu h.bnear,pole_unit v hu h.cnear,bias v hu hs h.bnear,Or.inl strict,h.xnear,?_⟩
  have hnorm := graph_unit v s 0 o p.1 o (pole_unit v hu hs) le_rfl h.xnear (by simp)
  change v ((p.2-_)-(y-_))<1
  rw [show (p.2-PolarSecant.graph s 0 p.1)-(y-PolarSecant.graph s 0 o)=
      (p.2-y)-(PolarSecant.graph s 0 p.1-PolarSecant.graph s 0 o) by ring]
  have dy := ultra v (p.2-y) 0 (PolarSecant.graph s 0 p.1-PolarSecant.graph s 0 o)
  rw [sub_zero,zero_sub,v.map_neg] at dy
  exact dy.trans_lt (max_lt h.ynear (hnorm.trans_lt h.xnear))

def bound (k J:ℕ) := 8*k*J+8*k*pcost k J
def quota (k J:ℕ) := yieldCost k (pcost k J) + (pcost k J)*(2*(16*k*pcost k J))

/-- One actual large block with a bona fide transverse chart (no additive tags
assumed), or three injective additive role labels on many genuine marks in
the original diagram. Both density constants are independent of the depth
of the valuation, and the first is independent of the requested block size. -/
theorem main [IsAlgClosed F] [NeZero (2:Residue v)] [Fintype A] [Fintype B] [Fintype C]
    (E:Finset I) (a:I→A) (b:I→B) (c:I→C) (pa:A→F×F) (pb:B→F×F) (pc:C→F×F) (q:I→F×F)
    (r o y:F) {k J n:ℕ} (hk:0<k) (hJ:0<J) (hn:bound k J≤n) (hd:n^2≤J*E.card)
    (hA:Fintype.card A≤n) (hB:Fintype.card B≤n) (hC:Fintype.card C≤n)
    (ab:Cap E a b k) (cb:Cap E c b k) (ac:Cap E a c k) (inj:Set.InjOn q (E:Set I)) (hr:v (r-o)=1)
    (marks:∀e∈E,Macro v r o y (pa (a e)) (pb (b e)) (pc (c e)) (q e))
    (cut:ℕ) (hcut:cut<n) : Yield v (quota k J) n cut E a b c := by
  let l := pcost k J
  have l0 : 0<l := by dsimp [l,pcost]; positivity
  have hnJ : 8*k*J≤n := (Nat.le_add_right ..).trans hn
  have hnL : 8*k*l≤n := (Nat.le_add_left ..).trans hn
  have nn : 0<n := (Nat.zero_le _).trans_lt hcut
  have qL : yieldCost k l≤quota k J := Nat.le_add_right ..
  obtain ⟨p,hp,S,hS,hsize,join,hcase⟩ := pivot v E b c (fun i ↦ (pb i).1) (fun i ↦ (pc i).1) hk hJ hnJ hd
    ((card_le_univ _).trans hB) ((card_le_univ _).trans hC) cb
  let s := (pc p).1
  obtain ⟨j,hj,jp⟩ := mem_image.mp hp
  have hs : v (s-r)<1 := by dsimp [s]; rw [←jp]; exact (marks j hj).cnear
  let f (u:B) := v ((pb u).1-s)
  let g (u:C) := v ((pc u).1-s)
  have small (z:F) (hz:v (z-r)<1) : v (z-s)<1 := (ultra v z r s).trans_lt (max_lt hz ((v.map_sub_swap ..).trans_lt hs))
  have ME := fun e he ↦ marks e (hS he)
  have si := inj.mono (coe_subset.mpr hS)
  rcases hcase with eqs|sc|sb
  · obtain ⟨M,hM,hcnt,R,mu⟩ := freeze S b c f g hk l0 hnL hsize ((card_le_univ _).trans hB) ((card_le_univ _).trans hC)
      (cap_subset hS (cap_swap cb)) eqs
    have hv (e) (he:e∈M) : v ((pb (b e)).1-(pc (c e)).1)=R := by
      have jn := join e (hM he)
      change max (f _) (g _)=_ at jn
      change ∀e∈S,f (b e)=g (c e) at eqs
      rw [←eqs e (hM he),max_self] at jn
      exact jn.symm.trans (mu e he)
    have D := dnonempty nn hcnt
    obtain ⟨e,he⟩ := D
    let u := (pb (b e)).1-s
    have vm : v u=R := mu e he
    have hp := v.pos_iff.mpr (sub_ne_zero.mpr ((ME e (hM he)).poles v))
    have um : u≠0 := v.pos_iff.mp (hp.trans_eq ((hv e he).trans vm.symm))
    have tc := pair v M a b c pa pb pc q s 0 o u (pole_unit v hr hs) um (small _ (ME e (hM he)).bnear) (si.mono (coe_subset.mpr hM))
      (fun i hi ↦ let d := ME i (hM hi); ⟨d.ha,d.hb,d.hc,d.small,d.xnear,(mu i hi).le.trans_eq vm.symm,((eqs i (hM hi)).symm.trans (mu i hi)).le.trans_eq vm.symm,(hv i hi).trans vm.symm⟩)
    have msz : TagLock.width M a b c≤n := max_le ((card_le_univ _).trans hA) (max_le ((card_le_univ _).trans hB) ((card_le_univ _).trans hC))
    have hcnt' := hcnt.trans (Nat.mul_le_mul_right M.card (show l*(2*(16*k*l))≤quota k J from Nat.le_add_left ..))
    exact ⟨M,hM.trans hS,Or.inl ⟨(Nat.pow_lt_pow_left hcut two_ne_zero).trans_le hcnt',(Nat.pow_le_pow_left msz 2).trans hcnt',tc⟩⟩
  · exact (PreparedAlternative.main v S a b c pa pb pc q s 0 o (y-PolarSecant.graph s 0 o) 1 hk l0 hnL hsize hA hB hC
      (cap_subset hS ab) (cap_subset hS cb) (cap_subset hS ac) si le_rfl (pole_unit v hr hs)
      (fun e he ↦ (ME e he).mark v hr hs (sc e he)) (fun e he ↦ small _ (ME e he).bnear) cut).mono v hS qL
  · exact ((PreparedAlternative.main v S a c b pa pc pb q s 0 o (y-PolarSecant.graph s 0 o) 1 hk l0 hnL hsize hA hC hB
      (cap_subset hS ac) (cap_subset hS (cap_swap cb)) (cap_subset hS ab) si le_rfl (pole_unit v hr hs)
      (fun e he ↦ ((ME e he).swap v).mark v hr hs (sb e he)) (fun e he ↦ small _ (ME e he).cnear) cut).swap v).mono v hS qL

end Erdos104.SameProfile
