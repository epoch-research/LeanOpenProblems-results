import Submission.StrictSpokes

/-! # Fixed median split-circle residue charts

The vertical (small split abscissa) role and the two nonvertical roles give
one scalar level and two scores. Pair caps and global star pivots produce a
single integral normalization; true centers and actual labels are retained. -/

namespace Erdos104.FixedSpokes
open Finset StarLock StrictSpokes PolarIntersection

section Residue
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

abbrev Residue := IsLocalRing.ResidueField v.integer

/-- A total version of residue, only used on integral inputs. -/
noncomputable def red (x:F) : Residue v :=
  if h : v x≤1 then IsLocalRing.residue v.integer ⟨x,(v.mem_integer_iff x).mpr h⟩ else 0

theorem red_lift (x : v.integer) : red v (x:F) = IsLocalRing.residue v.integer x := by
  simp [red,(v.mem_integer_iff _).mp x.2]

theorem red_eq_iff {x y : F} (hx : v x≤1) (hy : v y≤1) : red v x=red v y ↔ v (x-y)<1 := by
  let X : v.integer := ⟨x,hx⟩
  let Y : v.integer := ⟨y,hy⟩
  change red v (X:F)=red v (Y:F) ↔ _
  rw [red_lift v X,red_lift v Y,←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

/-- A radius-preserving affine coordinate frame, centered in each direction
separately. The two nonzero linear factors are inverse. -/
def frame (scale Z W : F) (p : F×F) : F×F := ((p.1-Z)/scale, (p.2-W)*scale)

theorem frame_hit {scale x y:F} (hscl : scale≠0) {p q:F×F} (h : Hit p q) :
    Hit (frame scale x y p) (frame scale x y q) := by
  unfold Hit frame at *
  dsimp only [Prod.fst,Prod.snd]
  field_simp
  linear_combination h

theorem xdiff (scale x y:F) (p q : F×F) :
    (frame scale x y p).1-(frame scale x y q).1=(p.1-q.1)/scale := by unfold frame; dsimp; ring

theorem ydiff (scale x y:F) (p q : F×F) :
    (frame scale x y p).2-(frame scale x y q).2=(p.2-q.2)*scale := by unfold frame; dsimp; ring

noncomputable def point (p : F×F) : Residue v × Residue v := (red v p.1,red v p.2)

def Integral (p : F×F) := v p.1≤1 ∧ v p.2≤1

theorem red_hit {a q:F×F} (ha : Integral v a) (hq : Integral v q) (h : Hit a q) :
    Hit (point v a) (point v q) := by
  let a₁ : v.integer := ⟨a.1,ha.1⟩
  let a₂ : v.integer := ⟨a.2,ha.2⟩
  let q₁ : v.integer := ⟨q.1,hq.1⟩
  let q₂ : v.integer := ⟨q.2,hq.2⟩
  have hi : (a₁-q₁)*(a₂-q₂)=1 := Subtype.ext h
  change (red v (a₁:F)-red v (q₁:F))*(red v (a₂:F)-red v (q₂:F))=1
  simp only [red_lift,←map_sub,←map_mul,hi,map_one]

/-- Subtracting the two circle hits gives an integral unit factor, including
at equal points. Its residue is site-only on a fixed center-abscissa class. -/
theorem common_secant {a b q:F×F} (ha : Integral v a) (hb : Integral v b) (hq : Integral v q)
    (hua : Hit a q) (hub : Hit b q) :
    ∃ g:F, a.2-b.2=g*(a.1-b.1) ∧ v g=1 ∧
      red v g= - ((red v a.1-red v q.1)*(red v b.1-red v q.1))⁻¹ := by
  let y := a.2-q.2
  let w := b.2-q.2
  have ya : v y≤1 := (v.mem_integer_iff y).mp <| v.integer.sub_mem ha.2 hq.2
  have wb : v w≤1 := (v.mem_integer_iff w).mp <| v.integer.sub_mem hb.2 hq.2
  have ax : v (a.1-q.1)≤1 := (v.mem_integer_iff _).mp <| v.integer.sub_mem ha.1 hq.1
  have bx : v (b.1-q.1)≤1 := (v.mem_integer_iff _).mp <| v.integer.sub_mem hb.1 hq.1
  have unit {x y:F} (h:x*y=1) (hx:v x≤1) (hy:v y≤1) : v y=1 := by
    refine le_antisymm hy ?_
    calc (1:Γ) = v (x*y) := by rw [h,map_one]
         _ = v x*v y := v.map_mul ..
         _ ≤ 1*v y := mul_le_mul' hx le_rfl
         _ = _ := one_mul _
  refine ⟨-(y*w),?_,?_,?_⟩
  · unfold y w
    change (a.1-q.1)*(a.2-q.2)=1 at hua
    change (b.1-q.1)*(b.2-q.2)=1 at hub
    linear_combination (b.2-q.2)*hua - (a.2-q.2)*hub
  · rw [v.map_neg,v.map_mul,show v y=1 from unit hua ax ya,show v w=1 from unit hub bx wb,mul_one]
  · have ha' := red_hit v ha hq hua
    have hb' := red_hit v hb hq hub
    let A : v.integer := ⟨a.2,ha.2⟩
    let B : v.integer := ⟨b.2,hb.2⟩
    let Q : v.integer := ⟨q.2,hq.2⟩
    change red v ((-((A-Q)*(B-Q)):v.integer):F)=_
    rw [red_lift,map_neg,map_mul,map_sub,map_sub,←red_lift,←red_lift,←red_lift]
    have hy : red v a.2-red v q.2=(red v a.1-red v q.1)⁻¹ :=
      ((mul_eq_one_iff_inv_eq₀ (left_ne_zero_of_mul_eq_one ha')).mp ha').symm
    have hw : red v b.2-red v q.2=(red v b.1-red v q.1)⁻¹ :=
      ((mul_eq_one_iff_inv_eq₀ (left_ne_zero_of_mul_eq_one hb')).mp hb').symm
    change -((red v a.2-red v q.2)*(red v b.2-red v q.2))=_
    rw [hy,hw,mul_inv_rev,mul_comm]

end Residue

section Scores
variable {k : Type*} [Field k]

def score (p : k×k) (X:k) := p.2-(p.1-X)⁻¹

theorem eq_score {a q:k×k} (h : Hit a q) : q.1≠a.1 ∧ q.2=score a q.1 := by
  have h1 := left_ne_zero_of_mul_eq_one h
  have h2 := (mul_eq_one_iff_inv_eq₀ h1).mp h
  exact ⟨(sub_ne_zero.mp h1).symm,by unfold score; linear_combination h2⟩

open Polynomial in
/-- Two unequal score records have at most two genuine coincidence levels.
The two artificial pole values of totalized inversion are excluded here. -/
theorem score_overlap [DecidableEq k] (s : Finset k) {a b : k×k} (hne : a≠b) :
    (s.filter fun t ↦ t≠a.1 ∧ t≠b.1 ∧ score a t=score b t).card ≤ 2 := by
  classical
  by_cases he : a.1=b.1
  · have hy : a.2≠b.2 := fun h ↦ hne (Prod.ext he h)
    simp [score,he,hy]
  · let p : k[X] := C (a.2-b.2)*(C a.1-X)*(C b.1-X)-C (b.1-a.1)
    have hP : p≠0 := by
      intro hz
      have h := congrArg (eval a.1) hz
      simp [p] at h
      exact he (sub_eq_zero.mp h)
    have hdeg : p.natDegree ≤2 := by dsimp [p]; compute_degree
    refine (card_le_card (t:=p.roots.toFinset) ?_).trans ((Multiset.toFinset_card_le _).trans (p.card_roots'.trans hdeg))
    intro t ht
    obtain ⟨-,hne₁,hne₂,hs⟩ := mem_filter.mp ht
    rw [Multiset.mem_toFinset,mem_roots hP]
    unfold score at hs
    change p.eval t=0
    simp [p]
    field_simp [sub_ne_zero.mpr hne₁.symm,sub_ne_zero.mpr hne₂.symm] at hs
    linear_combination hs

/-- Allow the two artificial pole evaluations when a finite scoring method
uses total functions instead of the actual Möbius relations. -/
theorem score_overlap_total [DecidableEq k] (s : Finset k) {a b : k×k} (hne : a≠b) :
    (s.filter fun t ↦ score a t=score b t).card≤4 := by
  classical
  have hsub : (s.filter fun t ↦ score a t=score b t) ⊆
      (s.filter fun t ↦ t≠a.1 ∧ t≠b.1 ∧ score a t=score b t) ∪ {a.1,b.1} := by
    intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    by_cases ha : t=a.1 <;> by_cases hb : t=b.1
    · simp [ha]
    · simp [ha]
    · simp [hb]
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,ha,hb,he⟩)
  have h := (card_le_card hsub).trans (card_union_le ..)
  have h2 := score_overlap s hne
  have hpair : ({a.1,b.1}:Finset k).card ≤ 2 := card_le_two
  omega

theorem score_injective (p:k×k) : Function.Injective (score p) := by
  intro x y h
  exact sub_right_inj.mp <| inv_injective <| sub_right_inj.mp h

theorem flat_overlap [DecidableEq k] (s:Finset k) (a:k×k) (r:k) :
    (s.filter fun t ↦ score a t=r).card≤1 :=
  card_le_one_iff.mpr fun hx hy ↦ score_injective _ ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

end Scores

section Charts
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

/-- A fixed median, allowing the last role to be either a flat extreme
or a second medium site. -/
structure AtScale (R:Γ) (a b c q : F×F) : Prop where
  ha : Hit a q
  hb : Hit b q
  hc : Hit c q
  small : radius v a q<R
  mid : radius v b q=R
  large : R≤radius v c q

/-- The integral-center normalized (same area scale) frame of a true mark. -/
structure Normalized (a b c q : F×F) : Prop extends AtScale v 1 a b c q where
  centerInt : Integral v q

theorem AtScale.positive {R : Γ} {a b c q:F×F} (h : AtScale v R a b c q) : 0<R :=
  h.mid ▸ radius_pos v h.hb

theorem normalized_radius {R:Γ} {scale:F} (hs : v scale=R) (Z W:F) (a q : F×F) :
    radius v (frame scale Z W a) (frame scale Z W q)=radius v a q/R := by
  unfold radius; rw [xdiff,v.map_div,hs]

theorem AtScale.normalize {R:Γ} {scale:F} (hs : v scale=R) (Z W:F) {a b c q : F×F}
    (H : AtScale v R a b c q) (hx : v (q.1-Z)≤R) (hy : v (q.2-W)≤R⁻¹) :
    let f := frame scale Z W
    Normalized v (f a) (f b) (f c) (f q) := by
  have r0 := H.positive v
  have h0 := v.pos_iff.mp (hs.symm ▸ r0)
  refine ⟨⟨frame_hit h0 H.ha,frame_hit h0 H.hb,frame_hit h0 H.hc,?_,?_,?_⟩,?_⟩
  · rw [normalized_radius v hs,div_lt_one₀ r0]; exact H.small
  · rw [normalized_radius v hs,H.mid,div_self r0.ne']
  · rw [normalized_radius v hs,one_le_div₀ r0]; exact H.large
  · constructor
    · change v ((q.1-Z)/scale)≤1
      rwa [v.map_div,hs,div_le_one₀ r0]
    · change v ((q.2-W)*scale)≤1
      erw [v.map_mul,hs,←le_div_iff₀ r0,one_div]; exact hy

theorem near_le_one {x y:F} (hx : v (x-y)≤1) (hy:v y≤1) : v x≤1 := by
  simpa only [sub_zero] using (ultra v x y 0).trans (max_le hx (by simpa using hy))

variable {I A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Global star pivots provide ONE actual affine frame in which the centers
are integral. This simultaneously handles all three strict spokes and two
equal majority spokes, even if the last role varies between these cases. -/
theorem chart (E : Finset I) (a : I→A) (b : I→B) (c : I→C) (p : A→F×F) (u : B→F×F)
    (s : C→F×F) (q : I→F×F) (R : Γ) {h k L : ℕ} (hE:E.Nonempty) (hk:0<k) (hh:0<h)
    (ab:Cap E a b k) (cb:Cap E c b k) (ha:(E.image a).card≤L*h) (hc:(E.image c).card≤L*h)
    (deg : 4*(k*h)*(E.image b).card≤E.card) (data : ∀e∈E,AtScale v R (p (a e)) (u (b e)) (s (c e)) (q e)) :
    ∃scale:F, v scale=R ∧ ∃a₀∈E.image a, ∃c₀∈E.image c, ∃M⊆E, E.card≤(2*L^2)*M.card ∧
      let f := frame scale (p a₀).1 (s c₀).2
      ∀e∈M, Normalized v (f (p (a e))) (f (u (b e))) (f (s (c e))) (f (q e)) := by
  classical
  obtain ⟨a₀,ha₀,c₀,hc₀,M,hM,hcnt,ht⟩ := weak_pivots E a b c (fun _ ↦ R) hE hk hh ab cb ha hc deg
  obtain ⟨t,ht'⟩ := hE
  refine ⟨(u (b t)).1-(q t).1,(data t ht').mid,a₀,ha₀,c₀,hc₀,M,hM,hcnt,?_⟩
  dsimp only
  intro e he
  obtain ⟨⟨i,hi,hia,-⟩,⟨j,hj,hjc,-⟩⟩ := ht e he
  have hi' := mem_filter.mp hi
  have hj' := mem_filter.mp hj
  have H := data e (hM he)
  have Hi := data i hi'.1
  have Hj := data j hj'.1
  have hbi := (ultra v (u (b i)).1 (q i).1 (p (a i)).1).trans (max_le Hi.mid.le
    ((v.map_sub_swap ..).trans_le Hi.small.le))
  rw [hi'.2,hia] at hbi
  have hw₁ := (inv_radius v Hj.hb).trans (congrArg Inv.inv Hj.mid)
  have hw₂ : v ((q j).2-(s (c j)).2)≤R⁻¹ := by
    rw [v.map_sub_swap,inv_radius v Hj.hc]
    exact (inv_le_inv₀ (radius_pos v Hj.hc) (Hj.positive v)).mpr Hj.large
  have hbj := (ultra v (u (b j)).2 (q j).2 (s (c j)).2).trans (max_le hw₁.le hw₂)
  rw [hj'.2,hjc] at hbj
  apply H.normalize v (data t ht').mid (p a₀).1 (s c₀).2
  · apply (ultra v (q e).1 (u (b e)).1 (p a₀).1).trans
    rw [v.map_sub_swap (q e).1]; exact max_le H.mid.le hbi
  · apply (ultra v (q e).2 (u (b e)).2 (s c₀).2).trans
    rw [v.map_sub_swap (q e).2,inv_radius v H.hb,H.mid]; exact max_le le_rfl hbj

/-- Integral last-role abscissas give a real Möbius record (i.e. an actual,
not artificial pole, test in the residue field); otherwise its score is a
constant residue ordinate. Which kind applies is decided by the site alone. -/
noncomputable def lastScore (c:F×F) (t:Residue v) : Residue v :=
  if v c.1≤1 then score (point v c) t else red v c.2

structure Valid (a b c q : F×F) : Prop where
  aZ : v a.1 ≤ 1
  bothB : Integral v b
  cW : v c.2 ≤ 1
  center : Integral v q
  testLevel : red v q.1=red v a.1
  activeB : red v a.1≠red v b.1
  middleScore : score (point v b) (red v a.1) = red v q.2
  circleC : v c.1≤1 ↔ radius v c q=1
  activeC : v c.1≤1 → red v a.1≠red v c.1
  hitScore : lastScore v c (red v a.1) = red v q.2

theorem Normalized.valid {a b c q : F×F} (H : Normalized v a b c q) : Valid v a b c q := by
  have ia := near_le_one v H.small.le H.centerInt.1
  have hqx := (red_eq_iff v ia H.centerInt.1).mpr H.small
  have ib : Integral v b := ⟨near_le_one v H.mid.le H.centerInt.1, near_le_one v
    ((inv_radius v H.hb).trans ((congrArg Inv.inv H.mid).trans inv_one)).le H.centerInt.2⟩
  have hc : v (c.2-q.2)≤1 := by
    rw [inv_radius v H.hc,←one_div,div_le_one₀ (radius_pos v H.hc)]; exact H.large
  have iw := near_le_one v hc H.centerInt.2
  have heval := eq_score (red_hit v ib H.centerInt H.hb)
  change red v q.1≠red v b.1 ∧ red v q.2=score (point v b) (red v q.1) at heval
  rw [←hqx] at heval
  have iffC : v c.1≤1 ↔ radius v c q=1 :=
    ⟨fun h ↦ le_antisymm ((v.mem_integer_iff _).mp (v.integer.sub_mem h H.centerInt.1)) H.large,
    fun h ↦ near_le_one v h.le H.centerInt.1⟩
  have hsc (h:v c.1≤1) := eq_score (red_hit v ⟨h,iw⟩ H.centerInt H.hc)
  refine ⟨ia,ib,iw,H.centerInt,hqx.symm,heval.1,heval.2.symm,iffC,fun h ↦ hqx ▸ (hsc h).1,?_⟩
  by_cases h:v c.1≤1
  · rw [lastScore,if_pos h,hqx]; exact (hsc h).2.symm
  · rw [lastScore,if_neg h]
    apply (red_eq_iff v iw H.centerInt.2).mpr
    have hr : 1<radius v c q := lt_of_le_of_ne H.large (fun e ↦ h (iffC.mpr e.symm))
    rw [inv_radius v H.hc]; exact inv_lt_one_of_one_lt₀ hr

/-- For an identical actual majority profile, the exact site secant ratio
has the prescribed residue direction (even when the site separation vanishes).
Thus its first-difference direction is determined by the opposite-role level. -/
theorem Normalized.same_profile {a b c q : F×F} (H : Normalized v a b c q) (hc : v c.1≤1)
    (same : red v b.1=red v c.1) :
    ∃ g:F, b.2-c.2=g*(b.1-c.1) ∧ v g=1 ∧ red v g= - ((red v b.1-red v a.1)^2)⁻¹ := by
  have V := H.valid v
  obtain ⟨g,hg,hgn,hgr⟩ := common_secant v V.bothB ⟨hc,V.cW⟩ V.center H.hb H.hc
  exact ⟨g,hg,hgn,by rwa [V.testLevel,←same,←pow_two] at hgr⟩

/-- Finite form with a density-only bound: a common affine frame yields
one level and a genuine (non-pole) pair of score hits at every retained
mark. Constant-score last sites are allowed, including a mixture of types. -/
theorem fixed (E : Finset I) (a : I→A) (b : I→B) (c : I→C) (p : A→F×F) (u : B→F×F)
    (s : C→F×F) (q : I→F×F) (R:Γ) {n k J : ℕ} (hk:0<k) (hJ:0<J) (hn:4*k*J≤n)
    (hden:n^2≤J*E.card) (ab:Cap E a b k) (cb:Cap E c b k)
    (ha:(E.image a).card≤n) (hb:(E.image b).card≤n) (hc:(E.image c).card≤n)
    (data : ∀e∈E,AtScale v R (p (a e)) (u (b e)) (s (c e)) (q e)) :
    ∃scale:F, v scale=R ∧ ∃a₀∈E.image a, ∃c₀∈E.image c, ∃M⊆E, n^2≤(2*J*(8*k*J)^2)*M.card ∧
      let f := frame scale (p a₀).1 (s c₀).2
      ∀e∈M, Valid v (f (p (a e))) (f (u (b e))) (f (s (c e))) (f (q e)) ∧
            Normalized v (f (p (a e))) (f (u (b e))) (f (s (c e))) (f (q e)) := by
  classical
  let r := 4*k*J
  let h := n/r
  have r0 : 0<r := by dsimp [r]; positivity
  have nn := r0.trans_le hn
  have hpos : 0<h := (Nat.le_div_iff_mul_le r0).mpr (by simpa using hn)
  have hsmall := Nat.mul_div_le n r
  have hbig : n≤(2*r)*h := by
    have htail : r≤r*h := by simpa only [mul_one] using Nat.mul_le_mul_left r (show 1≤h from hpos)
    have hm := Nat.mod_lt n r0
    have hm' := Nat.mod_add_div n r
    change n%r + r*h=n at hm'
    rw [mul_assoc]; omega
  have g : 4*(k*h)*(E.image b).card ≤ E.card := by
    apply Nat.le_of_mul_le_mul_left (c:=J) _ hJ
    calc J*(4*(k*h)*(E.image b).card) = (r*h)*(E.image b).card := by dsimp [r]; ring
         _ ≤ n*n := Nat.mul_le_mul hsmall hb
         _ ≤ _ := by simpa only [pow_two] using hden
  have e0 : E.Nonempty := card_pos.mp (by by_contra! h; rw [Nat.le_zero.mp h,mul_zero] at hden
                                          exact hden.not_gt (pow_pos nn _))
  obtain ⟨scale,hs,a₀,ha₀,c₀,hc₀,M,hM,hcnt,hfit⟩ := chart v E a b c p u s q R e0 hk hpos ab cb
    (ha.trans hbig) (hc.trans hbig) g data
  refine ⟨scale,hs,a₀,ha₀,c₀,hc₀,M,hM,(hden.trans (Nat.mul_le_mul_left _ hcnt)).trans_eq ?_,?_⟩
  · dsimp [r]; ring
  · exact fun e he ↦ ⟨(hfit e he).valid v,hfit e he⟩

end Charts
end Erdos104.FixedSpokes

