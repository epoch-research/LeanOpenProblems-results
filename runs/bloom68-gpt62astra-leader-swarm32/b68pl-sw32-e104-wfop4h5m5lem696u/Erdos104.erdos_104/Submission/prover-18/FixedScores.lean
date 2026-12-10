import Submission.PolarScoreCells
import Submission.FixedSpokes

/-! # Fixed median: three concrete alternatives on original marked subfamilies

A geometric fixed-median context provides its own affine frame (one for all
retained marks), scalar scores with non-poles at all evaluated marks, a full
coincident-profile family or a position peak, or a bounded rational roster.
-/

namespace Erdos104.FixedScores

open Finset FixedSpokes PolarScores
attribute [local instance] Classical.propDecidable Classical.decEq
noncomputable section
variable {F Γ I A B C : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]

/-- The last score is the same finite-site record as the middle one. -/
def Alike (v : Valuation F Γ) (b c : F×F) := v c.1≤1 ∧ point v b=point v c

def mid (v : Valuation F Γ) (b:F×F) : Record (Residue v) := .mob (red v b.1) (red v b.2)

def last (v : Valuation F Γ) (c:F×F) : Record (Residue v) :=
  if v c.1≤1 then .mob (red v c.1) (red v c.2) else .poly (red v c.2) 0 0

theorem aligned_iff (v:Valuation F Γ) (b c:F×F) : mid v b=last v c ↔ Alike v b c := by
  by_cases h: v c.1≤1 <;> simp [Alike,mid,last,h,point,Prod.mk.injEq]

theorem mark_scores (v:Valuation F Γ) {a b c q:F×F} (H : Valid v a b c q) :
    (mid v b).value (red v a.1)=red v q.2 ∧ (last v c).value (red v a.1)=red v q.2 ∧
    (mid v b).ok (red v a.1) ∧ (last v c).ok (red v a.1) := by
  refine ⟨H.middleScore,?_,H.activeB.symm,?_⟩
  · have h := H.hitScore
    by_cases hc : v c.1≤1
    · simpa only [last,lastScore,hc,if_pos,Record.value,score,point] using h
    · simpa [last,lastScore,hc,Record.value] using h
  · by_cases hc : v c.1≤1
    · simpa [last,hc,Record.ok] using (H.activeC hc).symm
    · simp [last,hc,Record.ok]

/-- Position control here refers to the *actual residual center*, not just
the formal pair of a test level and a score reading. -/
def CenterPeak (v : Valuation F Γ) (M:Finset I) (a:I→A) (b:I→B) (c:I→C) (q:I→F×F) (D h : ℕ) :=
  h^2 < M.card ∧ (width M b c a)^2 ≤ D*M.card ∧ ∃p,∀e∈M,point v (q e)=p

theorem separated (v:Valuation F Γ) (S:Finset I) (a:I→A) (b:I→B) (c:I→C) (x:A→F×F) (y:B→F×F)
    (z:C→F×F) (q:I→F×F) {k j n:ℕ} (h:ℕ)
    (wn : width S b c a ≤ n) (rich : n^2 ≤ j*S.card)
    (bc : Cap S b c k) (ca : Cap S c a k) (ba : Cap S b a k)
    (valid : ∀e∈S,Valid v (x (a e)) (y (b e)) (z (c e)) (q e))
    (sep : ∀e∈S,¬Alike v (y (b e)) (z (c e))) :
    ∃ M ⊆ S, CenterPeak v M a b c q (peakDensity j k) h ∨
      (n^2 ≤ 8*j*M.card ∧ Nonempty (ScalarRoster M b c a (fun i=>red v (x i).1) (testBound j k h))) := by
  classical
  let t i := red v (x i).1
  let Y e := red v (q e).2
  have hit e he := mark_scores v (valid e he)
  obtain ⟨M,hMS,ph | sm⟩ := roster_or_peak S b c a (mid v∘y) (last v∘z) t Y h wn rich bc ca ba
      (fun e he=>⟨(hit e he).1,(hit e he).2.1,mt (aligned_iff ..).mp (sep e he)⟩)
      (fun e he=>(hit e he).2.2)
  · obtain ⟨hm,hw,p,hp⟩ := ph
    refine ⟨M,hMS,Or.inl ⟨hm,hw,p,fun e he=>?_⟩⟩
    change (red v (q e).1,red v (q e).2) = p
    rw [(valid e (hMS he)).testLevel]; exact hp e he
  · exact ⟨M,hMS,Or.inr sm⟩

/-- The three competing branches for a normalized dense diagram. A dense
same-profile alternative has all genuine secants furnished by
`Normalized.same_profile`. Otherwise the large single residue position or
an actual bounded-multiplicity scalar chart is provided. -/
def Cases (v : Valuation F Γ) (M:Finset I) (a:I→A) (b:I→B) (c:I→C) (x:A→F×F) (y:B→F×F)
    (z:C→F×F) (q:I→F×F) (k j n h:ℕ) : Prop :=
    (n^2 ≤ j*M.card ∧ ∀e∈M,Alike v (y (b e)) (z (c e))) ∨
    ((∀e∈M,¬Alike v (y (b e)) (z (c e))) ∧
       ( CenterPeak v M a b c q (peakDensity j k) h ∨
         (n^2 ≤ 8*j*M.card ∧ Nonempty (ScalarRoster M b c a (fun i=>red v (x i).1) (testBound j k h)))))

theorem cap_restrict {M S:Finset I} {a:I→A} {b:I→B} {k:ℕ} (ab:Cap S a b k) (hs:M⊆S) : Cap M a b k :=
  fun i j => (card_le_card (filter_subset_filter _ hs)).trans (ab i j)

theorem cap_reverse {S:Finset I} {a:I→A} {b:I→B} {k:ℕ} (ab:Cap S a b k) : Cap S b a k := by
  intro i j; simpa only [and_comm] using ab j i

theorem norm_case (v:Valuation F Γ) (S:Finset I) (a:I→A) (b:I→B) (c:I→C) (x:A→F×F) (y:B→F×F)
    (z:C→F×F) (q:I→F×F) {k j n:ℕ} (h:ℕ)
    (wn : width S b c a ≤ n) (rich : n^2 ≤ j*S.card)
    (bc : Cap S b c k) (ca : Cap S c a k) (ba : Cap S b a k)
    (valid : ∀e∈S,Valid v (x (a e)) (y (b e)) (z (c e)) (q e)) :
    ∃ M ⊆ S, Cases v M a b c x y z q k (2*j) n h := by
  classical
  let E := S.filter (fun e=>Alike v (y (b e)) (z (c e)))
  let T := S.filter (fun e=>¬Alike v (y (b e)) (z (c e)))
  have h1 : E⊆S := filter_subset ..
  have h2 : T⊆S := filter_subset ..
  have hh : E.card+T.card=S.card := card_filter_add_card_filter_not ..
  by_cases hsel : S.card ≤ 2*E.card
  · refine ⟨E,h1,Or.inl ⟨(rich.trans (Nat.mul_le_mul_left _ hsel)).trans_eq (by ring),fun e he=>(mem_filter.mp he).2⟩⟩
  · have hsel' : S.card ≤ 2*T.card := by omega
    have wbound : width T b c a ≤ width S b c a := max_le_max (card_le_card (image_subset_image h2))
        (max_le_max (card_le_card (image_subset_image h2)) (card_le_card (image_subset_image h2)))
    have hd : n^2 ≤ 2*j*T.card := (rich.trans (Nat.mul_le_mul_left _ hsel')).trans_eq (by ring)
    obtain ⟨M,hMT,H⟩ := separated v T a b c x y z q h (wbound.trans wn) hd (cap_restrict bc h2)
         (cap_restrict ca h2) (cap_restrict ba h2) (fun e he=> valid e (h2 he)) (fun e he=>(mem_filter.mp he).2)
    exact ⟨M,hMT.trans h2, Or.inr ⟨fun e he=>(mem_filter.mp (hMT he)).2,H⟩⟩

/-- No normalized chart is assumed: obtain the frame, dense trichotomy and
all actual incidence data in the frame from the genuine `AtScale` population. -/
theorem fixed_case (v:Valuation F Γ) (E:Finset I) (a:I→A) (b:I→B) (c:I→C) (x:A→F×F) (y:B→F×F)
    (z:C→F×F) (q:I→F×F) (R:Γ) {k j n:ℕ} (h:ℕ) (hk:0<k) (hj:0<j) (enough:4*k*j≤n)
    (wn : width E b c a ≤ n) (rich : n^2 ≤ j*E.card)
    (bc : Cap E b c k) (ca : Cap E c a k) (ba : Cap E b a k)
    (hits : ∀e∈E,AtScale v R (x (a e)) (y (b e)) (z (c e)) (q e)) :
    ∃u:F, v u=R ∧ ∃i∈E.image a, ∃l∈E.image c, ∃M⊆E,
      let f := frame u (x i).1 (z l).2
      (∀e∈M,Normalized v (f (x (a e))) (f (y (b e))) (f (z (c e))) (f (q e))) ∧
      Cases v M a b c (f∘x) (f∘y) (f∘z) (f∘q) k (2*(2*j*(8*k*j)^2)) n h := by
  classical
  obtain ⟨hB,hC,hA⟩ := (show ∀i j l n:ℕ,max j (max l i)≤n → j≤n ∧ l≤n ∧ i≤n from by simp) _ _ _ _ wn
  have ab := cap_reverse ba
  have cb := cap_reverse bc
  obtain ⟨u,hu,i,hi,l,hl,S,hS,hr,H⟩ := fixed v E a b c x y z q R hk hj enough rich ab cb hA hB hC hits
  let f := frame u (x i).1 (z l).2
  have hw : width S b c a ≤ width E b c a := max_le_max (card_le_card (image_subset_image hS))
        (max_le_max (card_le_card (image_subset_image hS)) (card_le_card (image_subset_image hS)))
  obtain ⟨M,hM,hcase⟩ := norm_case v S a b c (f∘x) (f∘y) (f∘z) (f∘q) h (hw.trans wn) hr
    (cap_restrict bc hS) (cap_restrict ca hS) (cap_restrict ba hS) (fun e he=>(H e he).1)
  exact ⟨u,hu,i,hi,l,hl,M,hM.trans hS,fun e he=>(H e (hM he)).2,hcase⟩

end
end Erdos104.FixedScores
