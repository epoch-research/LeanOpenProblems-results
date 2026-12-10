import Submission.MacroSlopes

/-! # Extreme-circle intersections in sheared windows

The local intersection of a polar unit circle and a finite-spoke circle can
be chosen in original coordinates first. Its abscissa stays in the raw coarse
window, even at the transition where the finite-spoke circle's unrectified
slope is a unit. In rectified coordinates it satisfies sharper star bounds. -/

namespace Erdos104.ShearWindows
open Finset PolarIntersection StrictSpokes MacroSlopes StarLock

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

def wr (f:F→F) (p:F×F) := p.2-f p.1

def rect (f:F→F) (p:F×F) := (p.1,wr f p)

/-- Parameters for an opposite pair in one coarse chart, with independent
query points on the two circles. All are original, unsheared, coordinates. -/
structure Cross (a c p q : F×F) : Prop where
  unitX : v (c.1-a.1)=1
  polarY : 1<v (a.2-c.2)
  ha : Hit a p
  hc : Hit c q
  yactive : v (p.2-c.2)<v (a.2-c.2)
  xactive : v (q.1-a.1)<v (c.1-a.1)

theorem Cross.gap {a c p q : F×F} (h : Cross v a c p q) : 1<v (c.1-a.1)*v (a.2-c.2) :=
  by simpa only [h.unitX,one_mul] using h.polarY

theorem Cross.root [IsAlgClosed F] {a c p q : F×F} (h : Cross v a c p q) :
    let o := slot v a c
    Hit a o ∧ Hit c o ∧ v (o.1-a.1)<v (c.1-a.1) ∧
      ∀ t, Hit a t → Hit c t → v (t.1-a.1)<v (c.1-a.1) → t=o := by
  classical
  have H := Classical.choose_spec (star_windows v a c (h.gap v))
  dsimp only; rw [slot,dif_pos (h.gap v)]
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1⟩

/-- The canonically chosen `slot` lies close in ORIGINAL coordinates to two
coarse query points. A weak radius inequality at the unit-slope side does not
preclude strict input/output distances. -/
theorem Cross.coarse_slot [IsAlgClosed F] {a c p q : F×F} (h : Cross v a c p q) {D:Γ}
    (hd : D≤1) (h1 : v (p.1-q.1)<D) (h2 : v (p.2-q.2)<D) :
    v ((slot v a c).1-p.1)<D ∧ v ((slot v a c).2-q.2)<D := by
  have e0 := zero_lt_one.trans h.polarY
  have e2 := one_le_pow₀ (n:=2) h.polarY.le
  obtain ⟨r,⟨hra,hrc,hrx,hry⟩,-⟩ := open_window_intersection v a c p q D D (h.gap v)
    h.ha h.hc h.yactive h.xactive h1 h2 (hd.trans_eq h.unitX.symm)
    ((div_le_iff₀ (pow_pos e0 2)).mpr <| by simpa only [mul_one] using (mul_le_mul' (le_refl D) e2))
    (by rw [h.unitX,one_pow,div_one])
  have ay : v (a.2-p.2)=v (a.2-c.2) := shell v a.2 c.2 p.2 ((v.map_sub_swap ..).trans_lt h.yactive)
  have hnear : v (p.1-a.1)<1 := by
    rw [v.map_sub_swap p.1 a.1,←radius,←inv_inv (radius v a p),←inv_radius v h.ha,ay]
    exact inv_lt_one_of_one_lt₀ h.polarY
  have hz := (ultra v r.1 p.1 a.1).trans_lt (max_lt (hrx.trans_le hd) hnear)
  have eq := (h.root v).2.2.2 r hra hrc (hz.trans_eq h.unitX.symm)
  exact eq ▸ ⟨hrx,hry⟩

theorem Cross.inverse_at_slot [IsAlgClosed F] {a c p q : F×F} (h : Cross v a c p q) :
    let o := slot v a c
    v (o.1-p.1)=(v (a.2-c.2)^2)⁻¹*v (o.2-p.2) := by
  classical
  let o := slot v a c
  have ro := h.root v
  have norms := branch_norms v ro.2.1 ro.2.2.1 (h.gap v)
  have ay := shell v a.2 c.2 p.2 ((v.map_sub_swap ..).trans_lt h.yactive)
  dsimp only
  rw [hit_secant_x v ro.1 h.ha,norms.2.2,ay,pow_two,div_eq_mul_inv,mul_comm]

/-- Difference of raw ordinates in terms of the rectified and reference
ones, for any shear (no derivative assumption). -/
theorem raw_le (f : F→F) (p q : F×F) :
    v (p.2-q.2)≤ max (v (wr f p-wr f q)) (v (f p.1-f q.1)) := by
  convert map_add_le_max v (wr f p-wr f q) (f p.1-f q.1) using 2
  unfold wr; ring

theorem Cross.slot_inside [IsAlgClosed F] {a c p q : F×F} (h : Cross v a c p q)
    (f:F→F) (o:F) {D:Γ} (hd:D≤1)
    (hp:v (p.1-o)<D) (hq:v (q.1-o)<D) (hW:v (wr f p-wr f q)<D)
    (href:∀x, v (x-o)<D → ∀y,v (y-o)<D → v (f x-f y)≤v (x-y)) :
    v ((slot v a c).1-o)<D ∧ v ((slot v a c).2-q.2)<D := by
  have hxy := (ultra v p.1 o q.1).trans_lt (max_lt hp ((v.map_sub_swap ..).trans_lt hq))
  have h2 := (raw_le v f p q).trans_lt (max_lt hW ((href _ hp _ hq).trans_lt hxy))
  have hc := h.coarse_slot v hd hxy h2
  exact ⟨(ultra v _ p.1 _).trans_lt (max_lt hc.1 hp),hc.2⟩

/-- A strictly vertical secant remains so under any nonexpanding shear in
abscissa. Also handles equal endpoints without a `0<0` premise. -/
theorem vertical_rect {f:F→F} {p q:F×F} {L:Γ} (hL:L<1)
    (h:v (p.1-q.1)=L*v (p.2-q.2)) (hF:v (f p.1-f q.1)≤v (p.1-q.1)) :
    v (p.1-q.1)=L*v (wr f p-wr f q) := by
  by_cases e : p.2=q.2
  · have h0 := h
    rw [e,sub_self,map_zero,mul_zero,v.zero_iff,sub_eq_zero] at h0
    simp [e,h0,wr]
  · have h0 := v.pos_iff.mpr (sub_ne_zero.mpr e)
    have hs : v (f p.1-f q.1)<v (p.2-q.2) := by
      rw [h] at hF; exact hF.trans_lt ((mul_lt_mul_of_pos_right hL h0).trans_eq (one_mul _))
    have h' : wr f p-wr f q=(p.2-q.2)-(f p.1-f q.1) := by unfold wr; ring
    rwa [h',v.map_sub_eq_of_lt_left hs]

/-- For a pair drawn from a true `b`-star in the coarse envelope, a flat
rectified `c`-branch with possibly varying local secant yields strict
coordinate accuracy in every star subbox. No fixed-point or completeness
hypothesis is needed. -/
theorem Cross.slot_accuracy [IsAlgClosed F] {a c p q : F×F} (h : Cross v a c p q)
    (f:F→F) (o:F) {D D' s:Γ} (hd:D≤1) (hs:0<s) (hs':s≤1) (hd':0<D')
    (hp:v (p.1-o)<D) (hq:v (q.1-o)<D) (hW:v (wr f p-wr f q)<D)
    (href:∀x, v (x-o)<D → ∀y,v (y-o)<D → v (f x-f y)≤v (x-y))
    (flat:∀t:F×F, v (t.1-o)<D → Hit c t → ∃M:Γ, M<s ∧ v (wr f t-wr f q)≤M*v (t.1-q.1))
    (hz':v (p.1-q.1)≤D') (hw':v (wr f p-wr f q)≤ s*D') :
    v (p.1-(slot v a c).1)<D' ∧ v (wr f q-wr f (slot v a c))<s*D' := by
  let P := slot v a c
  let L := (v (a.2-c.2)^2)⁻¹
  have LP : v (P.1-p.1)=L*v (P.2-p.2) := h.inverse_at_slot v
  have l1 : L<1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ h.polarY (n:=2) (by decide))
  have rinside := (h.slot_inside v f o hd hp hq hW href).1
  have xcalc := vertical_rect v l1 LP (href _ rinside _ hp)
  obtain ⟨M,hm,hsec⟩ := flat P rinside (h.root v).2.1
  have lm := mul_lt_one_of_nonneg_of_lt_one_left zero_le l1 (hm.le.trans hs')
  have hcap := capture_bounds v (p:=rect f P) (qA:=rect f p) (qC:=rect f q) lm xcalc.le hsec
  change v (P.1-p.1) ≤ max (L*v (wr f p-wr f q)) (L*M*v (p.1-q.1)) ∧
         v (wr f P-wr f q) ≤ max (M*v (p.1-q.1)) (M*L*v (wr f p-wr f q)) at hcap
  have lh : L*(s*D')<D' := by
    rw [←mul_assoc]; exact (mul_lt_mul_of_pos_right (mul_lt_one_of_nonneg_of_lt_one_left zero_le l1 hs') hd').trans_eq (one_mul _)
  have mh := mul_lt_mul_of_pos_right hm hd'
  have hpos := mul_pos hs hd'
  rw [v.map_sub_swap p.1 P.1,v.map_sub_swap (wr f q) (wr f P)]
  exact ⟨hcap.1.trans_lt (max_lt ((mul_le_mul' le_rfl hw').trans_lt lh)
      ((mul_le_mul' le_rfl hz').trans_lt ((mul_lt_mul_of_pos_right lm hd').trans_eq (one_mul _)))),
    hcap.2.trans_lt (max_lt ((mul_le_mul' le_rfl hz').trans_lt mh)
      ((mul_le_mul' le_rfl hw').trans_lt ((mul_lt_mul_of_pos_right ((mul_comm M L).trans_lt lm) hpos).trans_eq (one_mul _))))⟩

/-- A common coarse center and two reciprocal spoke regimes automatically
supply the geometry needed by the transverse quadratic. -/
theorem cross_of_scales {a c p q : F×F} (ha : Hit a p) (hc : Hit c q)
    (hA : radius v a p<1) (hC : radius v c q=1)
    (hx : v (p.1-q.1)<1) (hy : v (p.2-q.2)≤1) : Cross v a c p q := by
  have hax := (ultra v q.1 p.1 a.1).trans_lt (max_lt ((v.map_sub_swap ..).trans_lt hx) ((v.map_sub_swap ..).trans_lt hA))
  have hcx : v (c.1-a.1)=1 := (shell v c.1 q.1 a.1 (hax.trans_eq hC.symm)).trans hC
  have hw : v (a.2-p.2)>1 := by
    rw [inv_radius v ha]; exact one_lt_inv_iff₀.mpr ⟨radius_pos v ha,hA⟩
  have hcw : v (p.2-c.2)≤1 := by
    apply (ultra v p.2 q.2 c.2).trans (max_le hy ?_)
    rw [v.map_sub_swap q.2,inv_radius v hc,hC,inv_one]
  have hae := shell v a.2 p.2 c.2 (hcw.trans_lt hw)
  exact ⟨hcx,hw.trans_eq hae.symm,ha,hc,(hcw.trans_lt hw).trans_eq hae.symm,hax.trans_eq hcx.symm⟩

/-- Inside an open unit-pole box the reference graph has unit slope norm
on all pairs, not just centers incident to any particular marked site. -/
theorem graph_unit (s h o x y:F) {D:Γ} (hs:v (s-o)=1) (hd:D≤1) (hx:v (x-o)<D) (hy:v (y-o)<D) :
    v (PolarSecant.graph s h x - PolarSecant.graph s h y)=v (x-y) := by
  have hsu (p:F) (hp:v (p-o)<D) : v (s-p)=1 :=
    (shell v s o p (((v.map_sub_swap ..).trans_lt hp).trans_le (hd.trans_eq hs.symm))).trans hs
  have hu : ∀p, v (p-o)<D → s≠p := fun p hp he ↦ by simpa [he] using hsu p hp
  rw [PolarSecant.graph_difference _ _ _ _ (hu _ hx) (hu _ hy),v.map_div,v.map_mul,hsu _ hx,hsu _ hy,
    mul_one,div_one,v.map_sub_swap]

/-- Exact rectified secant norm when both poles are units throughout the
coarse abscissa box; no assumption about tangency or nonzero secants. -/
theorem shear_norm (s h o:F) {c p q:F×F} (hc:Hit c p) (hc':Hit c q) {D:Γ}
    (hd:D≤1) (hs:v (s-o)=1) (hC:v (c.1-o)=1) (hp:v (p.1-o)<D) (hq:v (q.1-o)<D) :
    let f := PolarSecant.graph s h
    v (wr f p-wr f q) = v (p.1-q.1)*v (c.1-s)*v (c.1+s-p.1-q.1) := by
  have unit (z t:F) (hz:v (z-o)=1) (ht:v (t-o)<D) : v (z-t)=1 :=
    (shell v z o t (((v.map_sub_swap ..).trans_lt ht).trans_le (hd.trans_eq hz.symm))).trans hz
  have ne (z t:F) (hz:v (z-o)=1) (ht:v (t-o)<D) : z≠t := fun e ↦ by simpa [e] using unit _ _ hz ht
  have hb := PolarSecant.shear_difference_mul c.1 c.2 s h p.1 q.1 (ne _ _ hs hp) (ne _ _ hs hq)
    (ne _ _ hC hp) (ne _ _ hC hq)
  have hv := congrArg v hb
  simp only [map_mul,PolarSecant.den,unit _ _ hs hp,unit _ _ hs hq,unit _ _ hC hp,unit _ _ hC hq,
    mul_one] at hv
  dsimp only [wr]; rw [(FixedSpokes.eq_score hc).2,(FixedSpokes.eq_score hc').2]
  exact hv

theorem opposite_tail (s o z x y : F) {D:Γ} (hx:v (x-o)<D) (hy:v (y-o)<D) :
    v ((z+s-2*o)-(z+s-x-y))<D := by
  rw [show (z+s-2*o)-(z+s-x-y)=(x-o)+(y-o) by ring]
  exact (map_add_le_max v _ _).trans_lt (max_lt hx hy)

private theorem unit_diff (s o c:F) (hs:v (s-o)=1) (hc:v (c-o)=1) : v (c-s)≤1 := by
  apply (ultra v c o s).trans; rw [hc,v.map_sub_swap o s,hs,max_self]

private theorem bias_le (s o z:F) (hs:v (s-o)=1) (hz:v (z-o)=1) : v (z+s-2*o)≤1 := by
  rw [show z+s-2*o=(z-o)+(s-o) by ring]
  exact (map_add_le_max v _ _).trans (max_le hz.le hs.le)

/-- For a middle-site pole on the same side as the shear reference, only
its pole displacement controls its WHOLE star of rectified secants. -/
theorem middle_shear (s h o:F) {b p q:F×F} (hp:Hit b p) (hq:Hit b q) {D:Γ}
    (hd:D≤1) (hs:v (s-o)=1) (hb:v (b.1-o)=1) (hp':v (p.1-o)<D) (hq':v (q.1-o)<D)
    (hunit:v (b.1+s-2*o)=1) :
    v (wr (PolarSecant.graph s h) p-wr (PolarSecant.graph s h) q) = v (b.1-s)*v (p.1-q.1) := by
  have hc := opposite_tail v s o b.1 p.1 q.1 hp' hq'
  have hx : v (b.1+s-p.1-q.1)=1 := by
    calc v (b.1+s-p.1-q.1) = v ((b.1+s-2*o)-((b.1+s-2*o)-(b.1+s-p.1-q.1))) := by simp
         _ = v (b.1+s-2*o) := v.map_sub_eq_of_lt_left ((hc.trans_le hd).trans_eq hunit.symm)
         _ = _ := hunit
  rw [shear_norm v s h o hp hq hd hs hb hp' hq',hx,mul_one,mul_comm]

/-- A rectified unit site is flatter than a middle scale throughout a box
if either its pole is close to the reference or its opposite midpoint is
unresolved past this box. No uniform gap size or fixed `M` required. -/
theorem flat_shear (s h o:F) {c p q:F×F} (hp:Hit c p) (hq:Hit c q) {D m:Γ}
    (hd:D≤1) (hs:v (s-o)=1) (hc:v (c.1-o)=1) (hp':v (p.1-o)<D) (hq':v (q.1-o)<D)
    (hflat:v (c.1-s)< m ∨ v (c.1+s-2*o)<D ∧ D≤ m) :
    ∃M:Γ, M< m ∧ v (wr (PolarSecant.graph s h) p-wr (PolarSecant.graph s h) q)=M*v (p.1-q.1) := by
  refine ⟨v (c.1-s)*v (c.1+s-p.1-q.1),?_,?_⟩
  · have hh := opposite_tail v s o c.1 p.1 q.1 hp' hq'
    have hup : v (c.1+s-p.1-q.1) ≤ max (v (c.1+s-2*o)) (v ((c.1+s-2*o)-(c.1+s-p.1-q.1))) := by
      have hz := ultra v (c.1+s-p.1-q.1) (c.1+s-2*o) 0
      simpa only [sub_zero,v.map_sub_swap (c.1+s-p.1-q.1) (c.1+s-2*o),max_comm] using hz
    rcases hflat with hsmall|⟨ht,hD⟩
    · have hle := hup.trans (max_le (bias_le v s o c.1 hs hc) (hh.le.trans hd))
      exact ((mul_le_mul' (le_refl (v (c.1-s))) hle).trans_eq (mul_one _)).trans_lt hsmall
    · have hle := hup.trans_lt (max_lt ht hh)
      exact ((mul_le_mul' (unit_diff v s o c.1 hs hc) le_rfl).trans_eq (one_mul _)).trans_lt (hle.trans_le hD)
  · rw [shear_norm v s h o hp hq hd hs hc hp' hq']; ac_rfl

/-- A spill mark through persistent `a,c` already equals their coarse near
branch. Two representative centers inside the smaller box suffice to put
ALL such marks inside, without counting exits level by level. -/
theorem Cross.envelope [IsAlgClosed F] {a c p q t : F×F} (h : Cross v a c p q)
    (s h₀ o y:F) {D:Γ} (hd:D≤1) (hp:v (p.1-o)<D) (hq:v (q.1-o)<D)
    (hs:v (s-o)=1) (hc:v (c.1-o)=1) (hflat:v (c.1-s)<D ∨ v (c.1+s-2*o)<D)
    (hpa:Hit a t) (hpc:Hit c t) (hne:v (t.1-a.1)<1)
    (hpw:v (wr (PolarSecant.graph s h₀) p-y)<D^2) (hqw:v (wr (PolarSecant.graph s h₀) q-y)<D^2) :
    v (t.1-o)<D ∧ v (wr (PolarSecant.graph s h₀) t-y)<D^2 := by
  let f := PolarSecant.graph s h₀
  have hWt := (ultra v (wr f p) y (wr f q)).trans_lt (max_lt hpw ((v.map_sub_swap ..).trans_lt hqw))
  have d2 : D^2 ≤ D := by simpa only [pow_two,one_mul] using (mul_le_mul' hd (le_refl D))
  have ht := (h.root v).2.2.2 t hpa hpc (hne.trans_eq h.unitX.symm)
  have htx : v (t.1-o)<D := ht.symm ▸ (h.slot_inside v f o hd hp hq (hWt.trans_le d2)
    (fun x hx y hy ↦ (graph_unit v s h₀ o x y hs hd hx hy).le)).1
  have hw := flat_shear v s h₀ o hpc h.hc hd hs hc htx hq (hflat.imp_right fun h ↦ ⟨h,le_rfl⟩)
  obtain ⟨M,hm,hv⟩ := hw
  have xx := (ultra v t.1 o q.1).trans_lt (max_lt htx ((v.map_sub_swap ..).trans_lt hq))
  have hdy : v (wr f t -wr f q)<D^2 := hv.trans_lt (by
    rw [pow_two]; exact (mul_le_mul' le_rfl xx.le).trans_lt (mul_lt_mul_of_pos_right hm (zero_le.trans_lt hp)))
  exact ⟨htx,(ultra v (wr f t) (wr f q) y).trans_lt (max_lt hdy hqw)⟩

/-- One prepared true mark in the common same-sign or terminal opposite-sign
box. Speeds need not be separated from sites in unrelated stars. -/
structure Mark (s h o y:F) (D:Γ) (a b c p : F×F) : Prop where
  hitA : Hit a p
  hitB : Hit b p
  hitC : Hit c p
  smallA : radius v a p<1
  unitB : v (b.1-o)=1
  unitC : v (c.1-o)=1
  sameB : v (b.1+s-2*o)=1
  flatC : v (c.1-s)<v (b.1-s) ∨ v (c.1+s-2*o)<D ∧ D≤v (b.1-s)
  centerX : v (p.1-o)<D
  centerY : v (wr (PolarSecant.graph s h) p-y)<D

variable {I A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq I]

/-- The global two-coordinate unary tag lock applied directly to prepared
sheared unit-circle marks, including a mixture of same/opposite flat sites.
All inequalities are site/point values; no supplied intersection, secant,
completion, or invariant disk hypothesis. -/
theorem lock [IsAlgClosed F] (E:Finset I) (a:I→A) (b:I→B) (c:I→C)
    (pa:A→F×F) (pb:B→F×F) (pc:C→F×F) (q:I→F×F) (s h o y:F) (D:Γ) {k H L : ℕ}
    (hd:D≤1) (hs:v (s-o)=1) (hE:E.Nonempty) (hk:0<k) (hH:0<H) (ab:Cap E a b k) (cb:Cap E c b k)
    (ha : (E.image a).card≤L*H) (hc : (E.image c).card≤L*H)
    (minDeg : ∀i∈E,2*(2*(k*H))+1≤(star E b i).card) (qinj:Set.InjOn q (E:Set I))
    (marks:∀e∈E, Mark v s h o y D (pa (a e)) (pb (b e)) (pc (c e)) (q e)) :
    ∃ua:A→Γ, ∃uc:C→Γ, ∃M⊆E, E.card≤(L^3*(L+1)^2)*M.card ∧
      ∀e∈M, 0<ua (a e) ∧ 0<uc (c e) ∧ uc (c e)=v ((pb (b e)).1-s)*ua (a e) := by
  classical
  let f := PolarSecant.graph s h
  let d (i j : I) := v ((q i).1-(q j).1)
  let r (j:B) := v ((pb j).1-s)
  have speed {i} (hi:i∈E) {j} (hj:j∈star E b i) :
      v (wr f (q i)-wr f (q j))=r (b i)*d i j := by
    have mi := marks i hi
    have hju := mem_filter.mp hj
    have mj := marks j hju.1
    have hbj := hju.2 ▸ mj.hitB
    exact middle_shear v s h o mi.hitB hbj hd hs mi.unitB mi.centerX mj.centerX mi.sameB
  obtain ⟨ua,uc,M,hM,hu,hcnt⟩ := star_lock v E a b c (fun e ↦ (q e).1) (fun e ↦ wr f (q e)) r
    (fun u t ↦ (slot v (pa u) (pc t)).1) (fun u t ↦ wr f (slot v (pa u) (pc t)))
    hE hk hH ab cb ha hc minDeg (fun _ hi _ hj ↦ speed hi hj) (by
      dsimp only
      intro e he t ht hte i hi j hj
      have tet := mem_filter.mp ht
      have hne : q e≠q t := fun hf ↦ hte (qinj he tet.1 hf).symm
      have met := marks t tet.1
      have mtb := tet.2 ▸ met.hitB
      have dpos := v.pos_iff.mpr (sub_ne_zero.mpr ((hit_coords_ne v (marks e he).hitB mtb hne).1))
      have his := mem_filter.mp (mem_filter.mp hi).1
      have hjs := mem_filter.mp (mem_filter.mp hj).1
      have mi := marks i his.1
      have mj := marks j hjs.1
      have rjle := unit_diff v s o (pb (b j)).1 hs mj.unitB
      have rpos : 0<r (b j) := mj.flatC.elim (fun h' ↦ zero_le.trans_lt h')
        (fun h' ↦ (zero_le.trans_lt mj.centerX).trans_le h'.2)
      have hcentr := (ultra v (q i).1 o (q j).1).trans_lt (max_lt mi.centerX ((v.map_sub_swap ..).trans_lt mj.centerX))
      have hw := (ultra v (wr f (q i)) y (wr f (q j))).trans_lt (max_lt mi.centerY ((v.map_sub_swap ..).trans_lt mj.centerY))
      have href := fun x hx y hy ↦ (graph_unit v s h o x y hs hd hx hy).le
      have hraw := (raw_le v f (q i) (q j)).trans_lt (max_lt hw ((href _ mi.centerX _ mj.centerX).trans_lt hcentr))
      have rcj : radius v (pc (c j)) (q j)=1 :=
        (shell v _ o _ (((v.map_sub_swap ..).trans_lt mj.centerX).trans_le (hd.trans_eq mj.unitC.symm))).trans mj.unitC
      have X := cross_of_scales v mi.hitA mj.hitC mi.smallA rcj (hcentr.trans_le hd) (hraw.le.trans hd)
      have hx : d i j ≤ d e t := by
        refine (ultra v (q i).1 (q e).1 (q j).1).trans (max_le ?_ (mem_filter.mp hj).2)
        rw [v.map_sub_swap (q i).1 (q e).1]; exact (mem_filter.mp hi).2
      have hsp := speed his.1 (mem_filter.mpr ⟨hjs.1,hjs.2.trans his.2.symm⟩)
      rw [his.2,←hjs.2] at hsp
      have X' := X.slot_accuracy v f o hd rpos rjle dpos mi.centerX mj.centerX hw href
        (fun p hp hpc ↦ by
          obtain ⟨m,hm,hfit⟩ := flat_shear v s h o hpc mj.hitC hd hs mj.unitC hp mj.centerX mj.flatC
          exact ⟨m,hm,hfit.le⟩) hx (hsp.trans_le (mul_le_mul' le_rfl hx))
      exact hjs.2 ▸ X')
  exact ⟨ua,uc,M,hM,hcnt,hu⟩

end Erdos104.ShearWindows
