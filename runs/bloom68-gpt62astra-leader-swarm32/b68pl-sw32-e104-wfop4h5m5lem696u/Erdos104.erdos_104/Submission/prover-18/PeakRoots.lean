import Submission.FixedScores

/-! # True marked charts at a common center residue

At a position peak with distinct BC profiles, either a relatively large
subfamily admits transverse secants or a relatively large subfamily has a
single lifted antipodal root. The cardinality loss is independent of the
peak-size cutoff. All retained marks are genuine. -/

namespace Erdos104.FixedScores

open Finset FixedSpokes PolarScores PolarIntersection
attribute [local instance] Classical.decEq Classical.propDecidable
noncomputable section
variable {I A B C K Γ F : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]

/-- At a center with ordinate `w₀`, the residue of `w-w₀` determines both a
ray and its slope.  Unlike slope equality, ray equality distinguishes the
two antipodal residues when the residue characteristic is zero. -/
def ray (v:Valuation F Γ) (w₀ : Residue v) (p:F×F) := red v p.2 - w₀

theorem middle_params (v:Valuation F Γ) {P:Residue v×Residue v} {a b c q:F×F}
    (h:Normalized v a b c q) (hP:point v q=P) : ray v P.2 b≠0 ∧
    point v b = (P.1+(ray v P.2 b)⁻¹,P.2+ray v P.2 b) := by
  have hh := red_hit v (h.valid v).bothB h.centerInt h.hb
  rw [hP] at hh
  change ((point v b).1 - P.1)*ray v P.2 b=1 at hh
  have hr := right_ne_zero_of_mul_eq_one hh
  refine ⟨hr,Prod.ext ?_ (by simp [point,ray])⟩
  have hf := (mul_eq_one_iff_eq_inv₀ hr).mp hh
  simp only; linear_combination hf

theorem last_params (v:Valuation F Γ) {P:Residue v×Residue v} {a b c q:F×F}
    (h:Normalized v a b c q) (hP:point v q=P) (hr:ray v P.2 c≠0) :
    v c.1≤1 ∧ point v c = (P.1+(ray v P.2 c)⁻¹,P.2+ray v P.2 c) := by
  have hv := h.valid v
  have hc : v c.1≤1 := by
    by_contra hx
    apply hr
    change red v c.2 - P.2 = 0; apply sub_eq_zero.mpr
    have hsc := hv.hitScore
    rw [lastScore,if_neg hx] at hsc
    exact hsc.trans (congrArg Prod.snd hP)
  have hh := red_hit v ⟨hc,hv.cW⟩ h.centerInt h.hc
  rw [hP] at hh
  change ((point v c).1-P.1)*ray v P.2 c=1 at hh
  have hf := (mul_eq_one_iff_eq_inv₀ hr).mp hh
  exact ⟨hc,Prod.ext (by simp only; linear_combination hf) (by simp [point,ray])⟩

theorem opposed (v:Valuation F Γ) {P:Residue v×Residue v} {a b c q:F×F}
    (h:Normalized v a b c q) (hP:point v q=P) (hn:¬Alike v b c)
    (heq:(ray v P.2 b)^2=(ray v P.2 c)^2) :
    let r := ray v P.2 b
    r≠0 ∧ v c.1 ≤1 ∧ ray v P.2 c = -r ∧
      point v b=(P.1+r⁻¹,P.2+r) ∧ point v c=(P.1-r⁻¹,P.2-r) := by
  obtain ⟨hb,eb⟩ := middle_params v h hP
  have hc : ray v P.2 c≠0 := fun hz=>hb (by simpa [hz] using heq)
  obtain ⟨hc',ec⟩ := last_params v h hP hc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h|h
  · exact False.elim (hn ⟨hc',by rw [eb,ec,h]⟩)
  · have h' : ray v P.2 c = -ray v P.2 b := by rw [h,neg_neg]
    exact ⟨hb,hc',h',eb,by simpa [h',sub_eq_add_neg] using ec⟩

/-- A common tag on marked B,C pairs is concentrated on an actual factor of
size `m`, with `N² ≤ d m B C`. The bound has no logarithmic density loss. -/
theorem tag_block (S:Finset I) (sn:S.Nonempty) (b:I→B) (c:I→C) (y:B→K) (z:C→K)
    {d:ℕ} (bc:Cap S b c d) (tag:∀e∈S,y (b e)=z (c e)) :
    ∃ M⊆S, M.Nonempty ∧ S.card^2 ≤ d*M.card*((S.image b).card*(S.image c).card) ∧
      ∃ r,∀e∈M,y (b e)=r ∧ z (c e)=r := by
  classical
  let T := S.image fun e=> y (b e)
  let U (t:K) := S.filter fun e=> y (b e)=t
  let P (t:K) := (S.image b).filter fun i=> y i=t
  let Q (t:K) := (S.image c).filter fun j=> z j=t
  obtain ⟨r,hr,hm⟩ := T.exists_max_image (fun t=> (U t).card) (sn.image _)
  have hn : (U r).Nonempty := by
    obtain ⟨e,he,her⟩ := mem_image.mp hr
    exact ⟨e,mem_filter.mpr ⟨he,her⟩⟩
  have hcap t : (U t).card ≤ d*((P t).card*(Q t).card) := by
    let f e := (b e,c e)
    have belong e (he:e∈U t) : f e∈P t ×ˢ Q t := by
      obtain ⟨hE,ht⟩ := mem_filter.mp he
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ hE,ht⟩,
        mem_filter.mpr ⟨mem_image_of_mem _ hE,(tag e hE).symm.trans ht⟩⟩
    calc (U t).card = ∑ p∈P t ×ˢ Q t, ((U t).filter fun e=> f e=p).card := card_eq_sum_card_fiberwise belong
         _ ≤ ∑ _p∈P t ×ˢ Q t,d := by
           apply sum_le_sum; intro p _; apply le_trans _ (bc p.1 p.2)
           apply card_le_card; intro e he; obtain ⟨he,hp⟩ := mem_filter.mp he
           exact mem_filter.mpr ⟨(mem_filter.mp he).1,congrArg Prod.fst hp,congrArg Prod.snd hp⟩
         _ = _ := by simp [mul_comm d]
  have hs : S.card = ∑t∈T, (U t).card := card_eq_sum_card_fiberwise (fun _e he=> mem_image_of_mem _ he)
  have hb : (S.image b).card = ∑t∈T,(P t).card := by
    apply card_eq_sum_card_fiberwise; intro i hi; obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ he
  have hc : (S.image c).card = ∑t∈T,(Q t).card := by
    apply card_eq_sum_card_fiberwise; intro j hj; obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    rw [←tag e he]; exact mem_image_of_mem _ he
  refine ⟨U r,filter_subset ..,hn,?_,r,fun e he=>?_⟩
  · have hsq (t:K) (ht:t∈T) : (U t).card^2 ≤ (d*(U r).card*(P t).card)*(Q t).card := by
      simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul (hm t ht) (hcap t)
    have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul T (fun _ _=> Nat.zero_le _) (fun _ _=> Nat.zero_le _) hsq
    rw [←hs,←hc,←mul_sum,←hb, mul_assoc] at hh
    exact hh
  · obtain ⟨hE,ht⟩ := mem_filter.mp he
    exact ⟨ht,(tag e hE).symm.trans ht⟩

/-- Common lifted reference data for the opposite-pole parabolic chart. -/
def OpposedRoot (v:Valuation F Γ) (M:Finset I) (a:I→A) (b:I→B) (c:I→C) (x:A→F×F)
    (y:B→F×F) (z:C→F×F) (q:I→F×F) : Prop :=
  ∃ r o w:F, v (r-o)=1 ∧ ∀e∈M, Hit (x (a e)) (q e) ∧ Hit (y (b e)) (q e) ∧ Hit (z (c e)) (q e) ∧
    v ((x (a e)).1-(q e).1)<1 ∧ v ((q e).1-o)<1 ∧ v ((q e).2-w)<1 ∧
    v ((y (b e)).1-r)<1 ∧ v ((z (c e)).1-(2*o-r))<1

theorem opposed_lift (v:Valuation F Γ) (M:Finset I) (sn:M.Nonempty) (a:I→A) (b:I→B) (c:I→C)
    (x:A→F×F) (y:B→F×F) (z:C→F×F) (q:I→F×F) (P:Residue v×Residue v)
    (hn:∀e∈M,Normalized v (x (a e)) (y (b e)) (z (c e)) (q e)) (hp:∀e∈M,point v (q e)=P)
    (hnc:∀e∈M,¬Alike v (y (b e)) (z (c e))) (u:Residue v)
    (ht:∀e∈M,ray v P.2 (y (b e))=u ∧ -ray v P.2 (z (c e))=u) : OpposedRoot v M a b c x y z q := by
  classical
  have hparam e (he:e∈M) : v (z (c e)).1≤1 ∧ red v (y (b e)).1=P.1+u⁻¹ ∧ red v (z (c e)).1=P.1-u⁻¹ := by
    obtain ⟨Hb,Hc⟩ := ht e he
    have hc' : ray v P.2 (z (c e)) = -u := neg_eq_iff_eq_neg.mp Hc
    obtain ⟨_,hc,_,hb,hz⟩ := opposed v (hn e he) (hp e he) (hnc e he) (by simp [Hb,hc'])
    rw [Hb] at hb hz
    exact ⟨hc,congrArg Prod.fst hb,congrArg Prod.fst hz⟩
  obtain ⟨i,hi⟩ := sn
  let o := (q i).1
  let w := (q i).2
  let r := (y (b i)).1
  have ho : v o≤1 := (hn i hi).centerInt.1
  have hw : v w≤1 := (hn i hi).centerInt.2
  have hr : v r≤1 := ((hn i hi).valid v).bothB.1
  let O : v.integer := ⟨o,ho⟩
  let R : v.integer := ⟨r,hr⟩
  have hcz : v (2*o-r)≤1 := by
    rw [two_mul]; exact v.map_sub_le ((map_add_le_max v o o).trans (max_le ho ho)) hr
  have hred : red v (2*o-r)=P.1-u⁻¹ := by
    change red v (((2*O-R:v.integer):F))=_
    rw [red_lift,map_sub,map_mul,map_ofNat,←red_lift v O,←red_lift v R]
    have ho' : red v (O:F)=P.1 := congrArg Prod.fst (hp i hi)
    have hr' : red v (R:F)=P.1+u⁻¹ := (hparam i hi).2.1
    rw [ho',hr']; ring
  refine ⟨r,o,w,(hn i hi).mid,fun e he=>?_⟩
  obtain ⟨hi',hb,hc⟩ := hparam e he
  have hh := hn e he
  have eq := (hp e he).trans (hp i hi).symm
  refine ⟨hh.ha,hh.hb,hh.hc,hh.small,
    (red_eq_iff v hh.centerInt.1 ho).mp (congrArg Prod.fst eq),
    (red_eq_iff v hh.centerInt.2 hw).mp (congrArg Prod.snd eq),
    (red_eq_iff v (hh.valid v).bothB.1 hr).mp (hb.trans (hparam i hi).2.1.symm),
    (red_eq_iff v hi' hcz).mp (hc.trans hred.symm)⟩

/-- Exact split-circle divided difference along a shared site. Use either
projection as the independent variable, without first choosing charts. -/
theorem both_chords {p q r:F×F} (hp:Hit p q) (hr:Hit p r) :
    (q.2-r.2) = -((p.2-q.2)*(p.2-r.2))*(q.1-r.1) ∧
    (q.1-r.1) = -((p.1-q.1)*(p.1-r.1))*(q.2-r.2) := by
  unfold Hit at *
  exact ⟨by linear_combination (p.2-q.2)*hr-(p.2-r.2)*hp,
         by linear_combination (p.1-q.1)*hr-(p.1-r.1)*hp⟩

theorem vchord (v:Valuation F Γ) {p q r:F×F} (hp:Hit p q) (hr:Hit p r) (hqr:q≠r)
    (hq:v (p.1-q.1)<1) (hr':v (p.1-r.1)<1) : v (q.1-r.1)<v (q.2-r.2) := by
  have hh := (both_chords hp hr).2
  have hn : q.2-r.2≠0 := by
    intro h; rw [h,mul_zero] at hh; exact hqr (Prod.ext (sub_eq_zero.mp hh) (sub_eq_zero.mp h))
  rw [hh,map_mul,v.map_neg,map_mul]
  simpa only [one_mul] using mul_lt_mul_of_pos_right (mul_lt_one' hq hr') (v.pos_iff.mpr hn)

def slopeLift (v:Valuation F Γ) (w:Residue v) (p:F×F) : v.integer :=
  Function.surjInv IsLocalRing.residue_surjective (- (ray v w p)^2)

theorem slopeLift_spec (v:Valuation F Γ) (w:Residue v) (p:F×F) :
    IsLocalRing.residue v.integer (slopeLift v w p)= -(ray v w p)^2 := Function.surjInv_eq ..

theorem lchord (v:Valuation F Γ) (w:Residue v) {p q r:F×F} (hp:Hit p q) (hr:Hit p r) (hqr:q≠r)
    (hi:v p.2≤1) (hi':v q.2≤1) (hi'':v r.2≤1) (hq:red v q.2=w) (hr':red v r.2=w) :
    v ((q.2-r.2)-(slopeLift v w p :F)*(q.1-r.1)) < v (q.1-r.1) := by
  have hh := (both_chords hp hr).1
  have hn : q.1-r.1≠0 := by
    intro h; rw [h,mul_zero] at hh; exact hqr (Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp hh))
  let P:v.integer := ⟨p.2,hi⟩
  let Q:v.integer := ⟨q.2,hi'⟩
  let R:v.integer := ⟨r.2,hi''⟩
  let g := -((P-Q)*(P-R))
  have hred : IsLocalRing.residue v.integer g=IsLocalRing.residue v.integer (slopeLift v w p) := by
    rw [slopeLift_spec]; simp only [g,map_neg,map_mul,map_sub,←red_lift,ray]
    unfold P Q R; simp only [hq,hr',pow_two]
  have hsmall := (red_eq_iff v ((v.mem_integer_iff _).mp g.2) ((v.mem_integer_iff _).mp (slopeLift v w p).2)).mp
    (by rwa [red_lift,red_lift])
  change q.2-r.2=(g:F)*(q.1-r.1) at hh
  rw [hh,←sub_mul,map_mul]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall (v.pos_iff.mpr hn)

/-- Definitionally matches the two line-star and one vertical-star section
in a transverse chart, on the original injective center map. -/
def CrossedRoot (v:Valuation F Γ) (M:Finset I) (a:I→A) (b:I→B) (c:I→C) (q:I→F×F) : Prop :=
  ∃ u:B→v.integer, ∃ t:C→v.integer, Set.InjOn q (M:Set I) ∧
    (∀e∈M,∀f∈M,e≠f → a e=a f → v ((q e).1-(q f).1)<v ((q e).2-(q f).2)) ∧
    (∀e∈M,∀f∈M,e≠f → b e=b f → v (((q e).2-(q f).2)-(u (b e):F)*((q e).1-(q f).1))<v ((q e).1-(q f).1)) ∧
    (∀e∈M,∀f∈M,e≠f → c e=c f → v (((q e).2-(q f).2)-(t (c e):F)*((q e).1-(q f).1))<v ((q e).1-(q f).1)) ∧
    (∀e∈M,IsLocalRing.residue v.integer (u (b e))≠IsLocalRing.residue v.integer (t (c e)))

theorem crossed_lift (v:Valuation F Γ) (M:Finset I) (a:I→A) (b:I→B) (c:I→C) (x:A→F×F) (y:B→F×F) (z:C→F×F)
    (q:I→F×F) (P:Residue v×Residue v) (inj:Set.InjOn q (M:Set I))
    (hn:∀e∈M,Normalized v (x (a e)) (y (b e)) (z (c e)) (q e)) (hp:∀e∈M,point v (q e)=P)
    (hne:∀e∈M,(ray v P.2 (y (b e)))^2≠(ray v P.2 (z (c e)))^2) : CrossedRoot v M a b c q := by
  refine ⟨slopeLift v P.2 ∘ y,slopeLift v P.2 ∘ z,inj,?_,?_,?_,?_⟩
  · intro e he f hf hne hsame
    exact vchord v (hn e he).ha (hsame ▸ (hn f hf).ha) (inj.ne he hf hne)
      (hn e he).small (hsame ▸ (hn f hf).small)
  · intro e he f hf hne hsame
    exact lchord v P.2 (hn e he).hb (hsame ▸ (hn f hf).hb) (inj.ne he hf hne)
      ((hn e he).valid v).bothB.2 (hn e he).centerInt.2 (hn f hf).centerInt.2 (congrArg Prod.snd (hp e he)) (congrArg Prod.snd (hp f hf))
  · intro e he f hf hne hsame
    exact lchord v P.2 (hn e he).hc (hsame ▸ (hn f hf).hc) (inj.ne he hf hne)
      ((hn e he).valid v).cW (hn e he).centerInt.2 (hn f hf).centerInt.2 (congrArg Prod.snd (hp e he)) (congrArg Prod.snd (hp f hf))
  · intro e he; simp only [Function.comp_apply,slopeLift_spec,ne_eq,neg_inj]; exact hne e he

/-- All density losses in going from a peak to a proper common-root chart
are independent of the peak-size cutoff. -/
def peakLoss (d D:ℕ) := max 2 (4*d*D)

theorem peak_case (v:Valuation F Γ) (S:Finset I) (a:I→A) (b:I→B) (c:I→C) (x:A→F×F)
    (y:B→F×F) (z:C→F×F) (q:I→F×F) {d D h:ℕ} (bc:Cap S b c d) (inj:Set.InjOn q (S:Set I))
    (hn:∀e∈S,Normalized v (x (a e)) (y (b e)) (z (c e)) (q e))
    (hnc:∀e∈S,¬Alike v (y (b e)) (z (c e))) (peak:CenterPeak v S a b c q D h) :
    ∃M⊆S, S.card≤peakLoss d D*M.card ∧ h^2<peakLoss d D*M.card ∧
      (width M b c a)^2≤(D*peakLoss d D)*M.card ∧
      (CrossedRoot v M a b c q ∨ OpposedRoot v M a b c x y z q) := by
  classical
  obtain ⟨big,rich,P,hp⟩ := peak
  let pred e := (ray v P.2 (y (b e)))^2 = (ray v P.2 (z (c e)))^2
  let T := S.filter pred
  let U := S.filter fun e=> ¬pred e
  have tsub : T⊆S := filter_subset ..
  have usub : U⊆S := filter_subset ..
  have hst : T.card+U.card=S.card := card_filter_add_card_filter_not ..
  have hcase : ∃M⊆S, S.card≤peakLoss d D*M.card ∧ (CrossedRoot v M a b c q ∨ OpposedRoot v M a b c x y z q) := by
    by_cases hs : S.card≤2*U.card
    · exact ⟨U,usub,hs.trans (Nat.mul_le_mul_right _ (le_max_left ..)),Or.inl (crossed_lift v U a b c x y z q P
        (inj.mono usub) (fun e he=>hn e (usub he)) (fun e he=>hp e (usub he)) (fun _e he=>(mem_filter.mp he).2))⟩
    · have hst' : S.card≤2*T.card := by omega
      have Tn : T.Nonempty := card_pos.mp (by by_contra! h0; have := Nat.le_zero.mp h0; simp_all)
      obtain ⟨N,hNT,Nn,hr,r,tag⟩ := tag_block T Tn b c (ray v P.2 ∘ y) (fun j=>-ray v P.2 (z j)) (cap_restrict bc tsub) (by
        intro e he; obtain ⟨hE,ht⟩ := mem_filter.mp he
        exact (by simpa using (congrArg Neg.neg (opposed v (hn e hE) (hp e hE) (hnc e hE) ht).2.2.1).symm))
      have hNS := hNT.trans tsub
      have hw1 : (T.image b).card ≤ width S b c a := (card_le_card (image_subset_image tsub)).trans (le_max_left ..)
      have hw2 : (T.image c).card ≤ width S b c a := (card_le_card (image_subset_image tsub)).trans
        ((le_max_left ..).trans (le_max_right ..))
      have hp' : (T.image b).card * (T.image c).card ≤ D*S.card := ((Nat.mul_le_mul hw1 hw2).trans_eq (pow_two _).symm).trans rich
      have hSpos : 0 < S.card := Nat.zero_lt_of_lt big
      have hnlarge : S.card ≤ (4*d*D)*N.card := by
        refine Nat.le_of_mul_le_mul_right ?_ hSpos
        calc S.card*S.card ≤ (2*T.card)*(2*T.card) := Nat.mul_le_mul hst' hst'
             _ = 4*T.card^2 := by ring
             _ ≤ 4*(d*N.card*((T.image b).card*(T.image c).card)) := Nat.mul_le_mul_left _ hr
             _ ≤ 4*(d*N.card*(D*S.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp')
             _ = _ := by ring
      exact ⟨N,hNS,hnlarge.trans (Nat.mul_le_mul_right _ (le_max_right ..)),Or.inr
        (opposed_lift v N Nn a b c x y z q P (fun e he=> hn e (hNS he)) (fun e he=>hp e (hNS he))
          (fun e he=>hnc e (hNS he)) r tag)⟩
  obtain ⟨M,hs,hr,charts⟩ := hcase
  have hW : width M b c a ≤ width S b c a := max_le_max (card_le_card (image_subset_image hs))
    (max_le_max (card_le_card (image_subset_image hs)) (card_le_card (image_subset_image hs)))
  refine ⟨M,hs,hr,big.trans_le hr,(Nat.pow_le_pow_left hW 2).trans ?_,charts⟩
  exact (rich.trans (Nat.mul_le_mul_left _ hr)).trans_eq (mul_assoc ..).symm

end
end Erdos104.FixedScores
