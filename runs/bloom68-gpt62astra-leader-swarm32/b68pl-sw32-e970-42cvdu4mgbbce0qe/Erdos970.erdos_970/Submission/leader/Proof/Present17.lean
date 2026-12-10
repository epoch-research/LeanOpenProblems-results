import Submission.Proof.Cloud17
/-! Converting the output of the weighted-line inverse into bounded integer presentations,
including divisibility at composite constituent moduli and deleted-pivot charges. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Present17
open Curve17 Finset Polynomial
open scoped Polynomial
noncomputable section

structure Form where
  u : ℕ
  s : ℤ
  a : ℤ
  deriving DecidableEq

def Fits (F:Form) (t:Pt) : Prop := (F.u:ℤ)*t.2 = F.a+F.s*t.1

def leftOver (S:Finset Pt) (W:Finset Form) : Finset Pt := by
  classical exact S.filter (fun t=>∀F∈W,¬Fits F t)

lemma mem_leftOver {t:Pt} {S:Finset Pt} {W:Finset Form} : t∈leftOver S W ↔ t∈S ∧ ∀F∈W,¬Fits F t := by
  classical simp only [leftOver,mem_filter]

lemma step_size {α} (S:Finset α) (f:α→ℤ) (fi:Set.InjOn f S) {N u:ℕ} (hu:0<u)
    (hN:∀t∈S,(f t).natAbs≤N) (hd:∀t∈S,∀r∈S,(u:ℤ)∣f t-f r) : (S.card-1)*u≤2*N := by
  classical
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  let a:ℤ := (S.image f).min' (h.image _)
  obtain ⟨b,hb,he⟩:=mem_image.mp ((S.image f).min'_mem (h.image _))
  have hab : f b=a := he
  have lo (t) (ht:t∈S) : a ≤ f t := min'_le _ _ (mem_image_of_mem f ht)
  let g (t:α):ℕ := (f t-a).natAbs /u
  have dv (t) (ht:t∈S) : u ∣ (f t-a).natAbs := Int.natCast_dvd.mp (hab▸hd t ht b hb)
  have cert (t) (ht:t∈S) : (((g t*u:ℕ):ℤ))=f t-a := by
    rw [show g t*u=(f t-a).natAbs from Nat.div_mul_cancel (dv t ht)]
    exact Int.natAbs_of_nonneg (sub_nonneg.mpr (lo t ht))
  have hmap : Set.MapsTo g S (↑(range (2*N/u+1)):Set ℕ) := by
    intro t ht
    apply mem_range.mpr <| Nat.lt_succ_of_le (Nat.div_le_div_right (show (f t-a).natAbs≤2*N by
      apply (Int.natAbs_sub_le ..).trans
      rw [←hab]; have := hN _ ht; have := hN _ hb; omega))
  have inj : Set.InjOn g S := by
    intro t ht r hr eq
    apply fi ht hr
    have h1:=cert t ht; have h2:=cert r hr
    rw [eq] at h1; omega
  have bound:=card_le_card_of_injOn _ hmap inj; rw [card_range] at bound
  exact (Nat.le_div_iff_mul_le hu).mp (by simpa only [Nat.add_sub_cancel] using Nat.sub_le_sub_right bound 1)

/-- The primitive slope forces spacing in BOTH coordinates on a rich nonvertical line. -/
theorem rich_form (l:ℚ[X]) (hl:l.natDegree≤1) (S:Finset Pt) (ne:S.Nonempty) (hx:Set.InjOn (Prod.fst:Pt→ℤ) S)
    {N:ℕ} (box:∀t∈S,t.1.natAbs≤N ∧ t.2.natAbs≤N) (on:∀t∈S,l.eval (t.1:ℚ)=(t.2:ℚ)) :
    ∃F:Form,0<F.u ∧ F.s.natAbs.Coprime F.u ∧ (S.card-1)*F.u≤2*N ∧
      (S.card-1)*F.s.natAbs≤2*N ∧ F.a.natAbs≤N*(F.u+F.s.natAbs) ∧
      ((F.a:ℚ)=(F.u:ℚ)*l.coeff 0) ∧ ∀t∈S,Fits F t := by
  let s:=l.coeff 1
  let b:=s.num
  let u:=s.den
  obtain ⟨w,hw⟩:=ne
  let a:= (u:ℤ)*w.2-b*w.1
  have ep (t:Pt) (ht:t∈S): (u:ℚ)*t.2-(b:ℚ)*t.1=(u:ℚ)*l.coeff 0 := by
    have h:=on t ht
    rw [l.eval_eq_sum_range' (by omega:l.natDegree<2)] at h
    simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one] at h
    rw [←h, mul_add,←mul_assoc, show (u:ℚ)*l.coeff 1=(b:ℚ) from Rat.den_mul_eq_num _]
    ring
  have ec (t:Pt) (ht:t∈S) : (u:ℤ)*t.2-b*t.1=a := by
    dsimp [a]; exact_mod_cast (ep t ht).trans (ep w hw).symm
  have rel (r:Pt) (hr:r∈S) (t:Pt) (ht:t∈S) : (u:ℤ)*(r.2-t.2)=b*(r.1-t.1) := by
    linear_combination ec r hr - ec t ht
  have rel' (r:Pt) (hr:r∈S) (t:Pt) (ht:t∈S) : u*(r.2-t.2).natAbs=b.natAbs*(r.1-t.1).natAbs := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs (rel r hr t ht)
  have hdu : (S.card-1)*u≤2*N := by
    apply step_size S Prod.fst hx s.den_pos (fun t ht=>(box t ht).1)
    intro t ht r hr
    apply Int.natCast_dvd.mpr <| s.reduced.symm.dvd_of_dvd_mul_left ?_
    exact ⟨_,(rel' t ht r hr).symm⟩
  have hdb : (S.card-1)*b.natAbs≤2*N := by
    by_cases h0:b=0
    · simp [h0]
    have inj : Set.InjOn (Prod.snd:Pt→ℤ) S := by
      intro t ht r hr e
      have h:=rel t ht r hr
      change t.2=r.2 at e
      rw [e,sub_self,mul_zero,eq_comm,mul_eq_zero] at h
      exact hx ht hr (sub_eq_zero.mp (h.resolve_left h0))
    apply step_size S Prod.snd inj (Int.natAbs_pos.mpr h0) (fun t ht=>(box t ht).2)
    intro t ht r hr
    exact Int.natCast_dvd.mpr (s.reduced.dvd_of_dvd_mul_left ⟨_,rel' t ht r hr⟩)
  refine ⟨⟨u,b,a⟩,s.den_pos,s.reduced,hdu,hdb,?_,?_,fun t ht=>?_⟩
  · apply (Int.natAbs_sub_le ..).trans
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    calc _ ≤ u*N+b.natAbs*N := by gcongr <;> first | exact (box w hw).1 | exact (box w hw).2
         _=_ := by ring
  · change (a:ℚ) = (u:ℚ)*l.coeff 0
    push_cast [a]; exact ep w hw
  · change _=a+b*t.1; linarith [ec t ht]

/-- Divisibility at an arbitrary constituent `d`, ignoring any prime multiplicities.
`q` may be a deleted pivot or simply `1`. -/
theorem align {F:Form} {v:Pt} (hv:Fits F v) {d q r:ℤ}
    (h1:d∣q*v.1) (h2:d∣q*(v.2-r)) : d∣q*(F.a-(F.u:ℤ)*r) := by
  obtain ⟨a,ha⟩:=h1; obtain ⟨b,hb⟩:=h2
  refine ⟨(F.u:ℤ)*b-F.s*a,?_⟩
  unfold Fits at hv
  linear_combination -q*hv+(F.u:ℤ)*hb-F.s*ha

/-- Height and coprimality certificate on each retained presentation. -/
def Bounded (m N:ℕ) (F:Form) := 0<F.u ∧ F.s.natAbs.Coprime F.u ∧
    (m-1)*F.u ≤ 2*N ∧ (m-1)*F.s.natAbs ≤ 2*N ∧ F.a.natAbs ≤ N*(F.u+F.s.natAbs)

private lemma tall_exists (m:ℕ) (hm:0 < m) (S:Finset Pt) {N:ℕ} (box:∀s∈S,s.1.natAbs≤N ∧ s.2.natAbs≤N)
    (hx:Set.InjOn (Prod.fst:Pt→ℤ) S) (l:ℚ[X]) (good:l.natDegree≤1)
    (C:Finset Pt) (sub:C⊆S) (hc:m≤C.card) (hh:∀t∈C,l.eval (t.1:ℚ)=(t.2:ℚ)) :
    ∃F:Form,Bounded m N F ∧ (F.a:ℚ)=(F.u:ℚ)*l.coeff 0 ∧ ∀t∈C,Fits F t := by
  obtain ⟨F,u,c,b1,b2,hA,hi,on⟩:=rich_form l good C (card_pos.mp (hm.trans_le hc)) (hx.mono sub) (fun t h=>box t (sub h)) hh
  refine ⟨F,⟨u,c,(Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hc 1)).trans b1,
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hc 1)).trans b2,hA⟩,hi,on⟩

/-- There is at most a linear-in-threshold loss in discarding sparse lines. All others have
positive-denominator primitive-slope integer presentations whose coefficients are bounded by
box-height divided by richness. -/
theorem present_lines (S:Finset Pt) (L:Finset ℚ[X]) (hL:∀l∈L,l.natDegree≤1)
    (hx:Set.InjOn (Prod.fst:Pt→ℤ) S) {N m:ℕ} (box:∀t∈S,t.1.natAbs≤N ∧ t.2.natAbs≤N) (hm:0 < m) :
    ∃W:Finset Form,W.card≤L.card ∧ (∀F∈W, Bounded m N F ∧ ∃l∈L,(F.a:ℚ)=(F.u:ℚ)*l.coeff 0) ∧
      (leftOver S W).card ≤ (exceptional S L).card + L.card*(m-1) := by
  classical
  let P (l:ℚ[X]):=S.filter (fun s=>l.eval (s.1:ℚ)=(s.2:ℚ))
  let G:=L.filter (fun l=>m≤(P l).card)
  let J:=L.filter (fun l=>(P l).card < m)
  have select (l:ℚ[X]) : ∃F:Form, if l∈G then (Bounded m N F ∧ (F.a:ℚ)=(F.u:ℚ)*l.coeff 0 ∧ ∀t∈P l,Fits F t) else True := by
    by_cases h:l∈G
    · have hl:=mem_filter.mp h
      obtain ⟨F,hr⟩:=tall_exists m hm S box hx l (hL _ hl.1) (P l) (filter_subset ..) hl.2 (fun _ h=>(mem_filter.mp h).2)
      exact ⟨F,by simpa only [if_pos h] using hr⟩
    · exact ⟨⟨1,0,0⟩,by simp only [if_neg h]⟩
  choose r hif using select
  have hr (l) (hl:l∈G) := by have := hif l; rwa [if_pos hl] at this
  refine ⟨G.image r,card_image_le.trans (card_filter_le ..),?_,?_⟩
  · intro F hF; obtain ⟨l,hl,rfl⟩:=mem_image.mp hF
    exact ⟨(hr _ hl).1,l,(mem_filter.mp hl).1,(hr _ hl).2.1⟩
  · have sub: leftOver S (G.image r) ⊆ exceptional S L ∪ J.biUnion P := by
      intro t ht
      rcases mem_leftOver.mp ht with ⟨hS,hn⟩
      by_cases h:t∈exceptional S L
      · exact mem_union_left _ h
      · obtain ⟨l,hl,he⟩ : ∃l∈L,l.eval (t.1:ℚ)=(t.2:ℚ) := by
          by_contra! h'
          exact h (mem_exceptional.mpr ⟨hS,h'⟩)
        have ht':t∈P l := mem_filter.mpr ⟨hS,he⟩
        have hJ:l∈J := mem_filter.mpr ⟨hl,lt_of_not_ge (fun hg=>by
          have hG:l∈G:=mem_filter.mpr ⟨hl,hg⟩
          exact hn _ (mem_image_of_mem _ hG) ((hr _ hG).2.2 _ ht'))⟩
        exact mem_union_right _ (mem_biUnion.mpr ⟨l,hJ,ht'⟩)
    apply ((card_le_card sub).trans (card_union_le ..)).trans
    apply Nat.add_le_add_left (card_biUnion_le.trans ?_)
    calc _ ≤ ∑_∈J,(m-1) := sum_le_sum (fun l h=>by have := (mem_filter.mp h).2; omega)
         _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id]; exact Nat.mul_le_mul_right _ (card_filter_le ..)

/-- Every retained graph point supplies one integer host simultaneously for all queries.
The missing multiplier `q` may be chosen afresh in each divisibility query. -/
theorem all_factors (S:Finset Pt) (W:Finset Form) {t:Pt} (hs:t∈S) (h:t∉leftOver S W) :
    ∃F∈W,Fits F t ∧ ∀d q r:ℤ,d∣q*t.1 → d∣q*(t.2-r) → d∣q*(F.a-(F.u:ℤ)*r) := by
  classical
  obtain ⟨F,hF,ht⟩ : ∃F∈W,Fits F t := by by_contra! hn; exact h (mem_leftOver.mpr ⟨hs,hn⟩)
  exact ⟨F,hF,ht,fun _ _ _ h1 h2=>align ht h1 h2⟩

/-- Direct weighted prime witness -> bounded integer host catalog, preserving the inverse
quantity needed by the constituent-arm graph. -/
theorem present_witness {B N D k m : ℕ} (hB:10^9 ≤ B) (dB:D≤B) (nB:N≤B^3) (n1:1≤N)
    (k0:0 < k) (kd:2*k≤(D+1)^2) (hm:0 < m)
    (S:Finset Pt) (hx:Set.InjOn (Prod.fst : Pt→ℤ) (S:Set Pt)) (box:∀s∈S,s.1.natAbs≤N ∧ s.2.natAbs≤N)
    (Q:Finset ℕ) (hp:∀p∈Q,p.Prime) (tag:ℕ→Pt→ℕ) (cat:ℕ→Finset ℕ) (r:(p:ℕ)→ZMod p)
    (hi:∀p∈Q,∀s∈S,tag p s∈cat p → (s.2 : ZMod p)=r p-(tag p s : ZMod p)*s.1)
    (T:ℝ) (hit: ∀s∈S,T≤∑p∈Q, if tag p s∈cat p then Real.log p else 0)
    (pos : Real.log (((D+1:ℝ)^2*(N:ℝ)^(2*D))^2) < T)
    (price: 2*(∑p∈Q,(cat p).card*(2*D+1:ℝ)*Real.log p) ≤
      (k+1:ℝ)*(T-Real.log (((D+1:ℝ)^2*(N:ℝ)^(2*D))^2))) :
    ∃W:Finset Form,W.card≤(Nat.log 2 S.card+1)*D^2 ∧ (∀F∈W,Bounded m N F) ∧
      (leftOver S W).card ≤ 2*(k+D+144*D^2*(1+2*D)*(D+1)*B^2) + (Nat.log 2 S.card+1)*D^2*(m-1) := by
  obtain ⟨L,hc,lin,he⟩:=Cloud17.witness_lines hB dB nB n1 k0 kd S hx box Q hp tag cat r hi T hit pos price
  obtain ⟨W,hw,good,exc⟩:=present_lines S L lin hx box hm
  exact ⟨W,hw.trans hc,fun F h=>(good F h).1,exc.trans (Nat.add_le_add he (Nat.mul_le_mul_right _ hc))⟩

end
end Erdos970.Present17
