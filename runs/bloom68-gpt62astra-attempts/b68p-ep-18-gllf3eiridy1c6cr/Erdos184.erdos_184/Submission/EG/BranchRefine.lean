import Submission.EG.BranchCuts

/-! # Retaining the large parts of the cut refinement

The terminal parts being counted need not induce a high minimum degree.
Instead we propagate their **sum** of degree deficits; this allows initially
poor vertices without ever pruning their neighbors. -/
namespace EG.Branch
open Finset

structure Refined (E : Ed) (P : Vs) (t h : ℕ) (parts : Finset Vs) : Prop where
  sub : ∀ g ∈ parts, g ⊆ P
  apart : (parts : Set Vs).PairwiseDisjoint id
  wide : ∀ g ∈ parts, CutWidth g E h
  count : t*parts.card ≤ P.card
  missed : t*(P \ parts.biUnion id).card ≤ deficit E P t + 2*h*Buffer.charge P.card

/-- Cut along a sparse smaller side, charging it with the binary-log potential.
Only terminal parts of size at least `t` are kept. -/
theorem refine (E : Ed) (P : Vs) (t h : ℕ) : ∃ parts, Refined E P t h parts := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hw : CutWidth P E h
    · by_cases hbig : t ≤ P.card
      · exact ⟨{P},by simp,by simp,by simpa,by simpa,by simp⟩
      · refine ⟨∅,by simp,by simp,by simp,by simp,?_⟩
        simp only [biUnion_empty,sdiff_empty]
        exact (deficit_small E (le_of_not_ge hbig)).trans (Nat.le_add_right ..)
    simp only [CutWidth,not_forall,not_le] at hw
    obtain ⟨S,hS,hs,hhalf,hcut⟩ := hw
    let T := P \ S
    have hT : T ⊆ P := sdiff_subset
    have hd : Disjoint S T := disjoint_sdiff
    have hu : S ∪ T = P := union_sdiff_of_subset hS
    have hc : S.card + T.card = P.card := (card_union_of_disjoint hd).symm.trans (congrArg card hu)
    change (cross E S T).card < h*S.card at hcut
    have strict {C : Vs} (hC : C ⊆ P) (hlt : C.card < P.card) : C ⊂ P :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hC,fun e => hlt.ne (congrArg card e)⟩
    obtain ⟨A,ha⟩ := ih S (strict hS (by omega))
    obtain ⟨B,hb⟩ := ih T (strict hT (by omega))
    have hAB (g : Vs) (hg : g ∈ A) (k : Vs) (hk : k ∈ B) : Disjoint g k := hd.mono (ha.sub g hg) (hb.sub k hk)
    have hU : A.biUnion id ⊆ S := biUnion_subset_iff_forall_subset.mpr ha.sub
    have hW : B.biUnion id ⊆ T := biUnion_subset_iff_forall_subset.mpr hb.sub
    have hu' : (A ∪ B).biUnion id ⊆ P := by rw [union_biUnion,← hu]; exact union_subset_union hU hW
    have hm : (P \ (A ∪ B).biUnion id).card = (S \ A.biUnion id).card + (T \ B.biUnion id).card := by
      have h₁ := card_sdiff_add_card_eq_card hU
      have h₂ := card_sdiff_add_card_eq_card hW
      have h₃ := card_sdiff_add_card_eq_card hu'
      rw [union_biUnion,card_union_of_disjoint (hd.mono hU hW)] at h₃
      rw [union_biUnion]
      omega
    refine ⟨A ∪ B,fun g hg => (mem_union.mp hg).elim (fun hm => (ha.sub g hm).trans hS)
      (fun hm => (hb.sub g hm).trans hT),?_,fun g hg => (mem_union.mp hg).elim (ha.wide g) (hb.wide g),?_,?_⟩
    · intro a h₁ b h₂ hn
      rcases mem_union.mp h₁ with aa | ab <;> rcases mem_union.mp h₂ with ba | bb
      · exact ha.apart aa ba hn
      · exact hAB _ aa _ bb
      · exact (hAB _ ba _ ab).symm
      · exact hb.apart ab bb hn
    · calc
        _ ≤ t*(A.card+B.card) := Nat.mul_le_mul_left _ (card_union_le ..)
        _ ≤ _ := by rw [Nat.mul_add,← hc]; exact Nat.add_le_add ha.count hb.count
    · have hdef := deficit_split E t hd hu
      have hdrop := Nat.mul_le_mul_left (2*h) (Buffer.charge_split hc.le hhalf hs)
      have hpay := Nat.mul_le_mul_left 2 hcut.le
      rw [hm,Nat.mul_add]
      simp only [Nat.mul_add] at hdrop
      rw [← Nat.mul_assoc] at hpay
      have := ha.missed
      have := hb.missed
      omega

/-- Convert the integer loss, count and mark bounds into the order budget
in `Branches`. No assumption on the proportion of poor vertices *in each
part* is made. -/
theorem order_budget {E : Ed} {Q B G : Vs} {t w L κ : ℕ} {parts : Finset Vs}
    (hp : Refined E (Q \ B) t (2*w) parts) (hB : B ⊆ Q) (hG : G ⊆ Q \ B)
    (hl : ∀ x ∈ G, 2*t ≤ (nbr E (Q \ B) x).card) (hpoor : ((Q \ B) \ G).card ≤ 2*κ*B.card)
    (hmarks : 1000000*κ*B.card ≤ Q.card) (hκ : 1 ≤ κ) (hL : 40000 ≤ L)
    (ht : t = w*L^2) (hw : 0 < w) (hlog : Buffer.charge (Q \ B).card ≤ L*(Q \ B).card) :
    1000*((Q \ parts.biUnion id).card + parts.card) ≤ Q.card := by
  let P := Q \ B
  have hP : P ⊆ Q := sdiff_subset
  have hsize : P.card ≤ Q.card := card_le_card hP
  have hu : parts.biUnion id ⊆ P := biUnion_subset_iff_forall_subset.mpr hp.sub
  have he : (Q \ parts.biUnion id).card = B.card + (P \ parts.biUnion id).card := by
    have h₁ := card_sdiff_add_card_eq_card hu
    have h₂ := card_sdiff_add_card_eq_card (hu.trans hP)
    have h₃ := card_sdiff_add_card_eq_card hB
    change P.card + B.card = Q.card at h₃
    omega
  have hrate : 40000*(w*L) ≤ t := by
    rw [ht,pow_two]; nlinarith only [Nat.mul_le_mul_left (w*L) hL]
  have htbig : 10000 ≤ t := by
    have hpos : 0 < w*L := Nat.mul_pos hw (by omega)
    omega
  have hcnt := (Nat.mul_le_mul_right parts.card htbig).trans (hp.count.trans hsize)
  have hdef := (deficit_good E hG hl).trans (Nat.mul_le_mul_left (2*t) hpoor)
  have hmiss := hp.missed.trans (Nat.add_le_add hdef (Nat.mul_le_mul_left (2*(2*w)) hlog))
  change t*(P \ parts.biUnion id).card ≤ _ + 2*(2*w)*(L*P.card) at hmiss
  have hm : 10000*(P \ parts.biUnion id).card ≤ 40000*κ*B.card + P.card := by
    apply Nat.le_of_mul_le_mul_left (c := t) _ (by omega)
    nlinarith only [Nat.mul_le_mul_left 10000 hmiss,Nat.mul_le_mul_right P.card hrate]
  have hmark' := Nat.mul_le_mul_right B.card hκ
  rw [Nat.one_mul] at hmark'
  rw [he]
  rw [Nat.mul_assoc] at hmarks hm
  omega

end EG.Branch
