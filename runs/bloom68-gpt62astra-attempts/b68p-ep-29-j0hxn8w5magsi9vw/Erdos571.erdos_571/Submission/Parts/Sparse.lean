import Submission.Parts.Paths

/-! Extraction from a layered family with bounded multiplicity on all short segments. -/
namespace ET.LinkProof
open Finset
noncomputable section
variable {α V : Type} {k : ℕ}

open Classical in
lemma greedy (S : Finset α) (R : α → α → Prop) (hR : ∀ a, R a a)
    (symm : ∀ a ∈ S, ∀ b ∈ S, R a b → R b a) (q : ℕ)
    (hb : ∀ a ∈ S, (S.filter (R a)).card ≤ q) :
    ∃ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, R a b → a = b) ∧ S.card ≤ q * T.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
      · exact ⟨∅,Subset.rfl,by simp,by simp⟩
      let D := S.filter (R a)
      have hd : D ⊆ S := filter_subset _ _
      have had : a ∈ D := mem_filter.mpr ⟨ha,hR a⟩
      have hs : S \ D ⊆ S := sdiff_subset
      obtain ⟨T,ht,hind,hsize⟩ := ih (S \ D) (sdiff_ssubset hd ⟨a,had⟩)
        (fun b h c h' => symm b (hs h) c (hs h'))
        (fun b h => (card_le_card (filter_subset_filter _ hs)).trans (hb b (hs h)))
      have hnot (b) (h : b ∈ T) : ¬ R a b := fun hab => (mem_sdiff.mp (ht h)).2 (mem_filter.mpr ⟨hs (ht h),hab⟩)
      refine ⟨insert a T, insert_subset ha (ht.trans hs), ?_, ?_⟩
      · intro b h c h' e
        rcases mem_insert.mp h with hb | hb <;> rcases mem_insert.mp h' with hc | hc
        · exact hb.trans hc.symm
        · subst b; exact (hnot _ hc e).elim
        · subst c; exact (hnot _ hb (symm _ (hs (ht hb)) _ ha e)).elim
        · exact hind _ hb _ hc e
      · rw [card_insert_of_notMem (fun h => hnot _ h (hR _)), Nat.mul_succ]
        have := card_sdiff_add_card_eq_card hd; have := hb a ha; dsimp [D] at *; omega

/-- An indexed connector gives exactly the list chain required by `Link`. -/
lemma chain_seq {G : SimpleGraph V} {p : Seq V (k+1)} (hp : Walks G p) :
    (pt p 0 :: (List.ofFn (fun i : Fin k => pt p (i+1)) ++ [pt p (k+1)])).IsChain G.Adj := by
  have hc : (List.ofFn p).IsChain G.Adj := List.isChain_ofFn.mpr (fun i h => by simpa [pt_eq _ (show i ≤ k+1 by omega),pt_eq _ (show i+1 ≤ k+1 by omega)] using hp i (by omega))
  convert hc using 1
  rw [List.ofFn_succ, List.ofFn_succ' (f := fun i => p i.succ),List.concat_eq_append]
  have hm : (fun i : Fin k => pt p (i+1)) = (fun i : Fin k => p i.castSucc.succ) := funext (fun i => pt_eq p (by omega))
  simp only [hm, pt_eq p (Nat.zero_le _),pt_eq p (le_refl _)]
  rfl

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)

lemma sparse_extract {B D : ℕ} (hdeg : ∀ v, G.degree v ≤ D)
    (P : Finset (Seq V (k+3))) (hw : ∀ p ∈ P, Walks G p)
    (tag : V → Fin (k+4)) (hl : ∀ p ∈ P, ∀ i, tag (p i) = i)
    (hP : P.Nonempty) (ht : Thin P (k+1) B) :
    ∃ L : Link G c k, Fintype.card L.X + Fintype.card L.Y ≤ 2*D ∧
      P.card ≤ (Fintype.card V * Fintype.card V) * ((B+k*(B*B))*L.edges.card) := by
  classical
  obtain ⟨p₀,h₀⟩ := hP
  let : Nonempty V := ⟨pt p₀ 0⟩
  obtain ⟨⟨w,h⟩,_,hbig⟩ := big_fib P univ ends univ_nonempty (fun _ _ => mem_univ _)
  let Q := fib P ends (w,h)
  change P.card ≤ (univ : Finset (V × V)).card * Q.card at hbig
  have hnQ : Q.Nonempty := card_pos.mp (by by_contra! h'; have := card_pos.mpr (show P.Nonempty from ⟨p₀,h₀⟩); rw [Nat.eq_zero_of_le_zero h',mul_zero] at hbig; omega)
  have hq (p) (hp : p ∈ Q) : p ∈ P := (mem_fib.mp hp).1
  have hends (p) (hp : p ∈ Q) : pt p 0 = w ∧ pt p (k+3) = h := Prod.mk.inj (mem_fib.mp hp).2
  let ep (p : Seq V (k+3)) := (pt p 1,pt p (k+2))
  let mid (p : Seq V (k+3)) (i : Fin k) := pt p (i+2)
  let R (p q : Seq V (k+3)) := ep p = ep q ∨ ∃ i, mid p i = mid q i
  let F := B + k*(B*B)
  have bound (p) (_hp : p ∈ Q) : (Q.filter (R p)).card ≤ F := by
    let A := fib Q ep (ep p)
    let M (i : Fin k) := fib Q (mid · i) (mid p i)
    have ha : A.card ≤ B := by
      refine (count_inj (T := fib (subfam P 1 (k+1)) ends (ep p)) (seg 1 (k+1)) ?_ ?_).trans (ht _ _ (by omega) (by omega) _)
      · intro q hq'; obtain ⟨hq',he⟩ := mem_fib.mp hq'; apply mem_fib.mpr
        exact ⟨mem_image_of_mem _ (hq q hq'),by simpa [ends,pt_seg,ep,Nat.add_comm 1 (k+1),Nat.add_assoc] using he⟩
      · intro q hq' r hr' he; apply seq_ext; intro t ht'
        have eq₁ := hends q (mem_fib.mp hq').1; have eq₂ := hends r (mem_fib.mp hr').1
        rcases show t = 0 ∨ t = k+3 ∨ (0 < t ∧ t ≤ k+2) by omega with rfl | rfl | hmid
        · exact eq₁.1.trans eq₂.1.symm
        · exact eq₁.2.trans eq₂.2.symm
        · simpa [seg,show 1+(t-1)=t by omega] using congrFun he ⟨t-1,by omega⟩
    have hm (i : Fin k) : (M i).card ≤ B*B := by
      apply split_bound ht (i := i+2) (by omega) (by omega) (by omega) _ (fun _ hp => hq _ (mem_fib.mp hp).1) w h (mid p i)
      intro q hq'; exact ⟨(mem_fib.mp (mem_fib.mp hq').1).2,(mem_fib.mp hq').2⟩
    have sub : Q.filter (R p) ⊆ A ∪ univ.biUnion M := by
      intro q hq'; obtain ⟨hq',he | ⟨i,he⟩⟩ := mem_filter.mp hq'
      · exact mem_union_left _ (mem_fib.mpr ⟨hq',he.symm⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_fib.mpr ⟨hq',he.symm⟩⟩)
    have hU := card_biUnion_le_card_mul univ M (B*B) (fun i _ => hm i)
    simpa [F] using (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add ha hU))
  obtain ⟨T,hT,hsep,hsize⟩ := greedy Q R (fun _ => Or.inl rfl) (fun _ _ _ _ he => he.elim (fun h => Or.inl h.symm) (fun ⟨i,e⟩ => Or.inr ⟨i,e.symm⟩)) F (fun p hp => by convert! bound p hp using 3)
  let X := T.image (fun p => (ep p).1)
  let Y := T.image (fun p => (ep p).2)
  let pair (p : T) : X × Y := (⟨_,mem_image_of_mem _ p.property⟩, ⟨_,mem_image_of_mem _ p.property⟩)
  have pair_inj : Function.Injective pair := by
    intro p q he; apply Subtype.ext; apply hsep _ p.property _ q.property; left
    exact Prod.ext (congrArg (fun z => z.1.val) he) (congrArg (fun z => z.2.val) he)
  let E := univ.image pair
  have rep (e : E) : ∃ p : T, pair p = e.val := by simpa [E] using e.property
  let pick (e : E) : T := (rep e).choose
  have spec (e : E) : pair (pick e) = e.val := (rep e).choose_spec
  have lspec (e : E) : pt (pick e).val 1 = e.val.1.val := congrArg (fun z => z.1.val) (spec e)
  have rspec (e : E) : pt (pick e).val (k+2) = e.val.2.val := congrArg (fun z => z.2.val) (spec e)
  have tags (p) (hp : p ∈ Q) (i) (hi : i ≤ k+3) : (tag (pt p i)).val = i := by rw [pt_eq _ hi,hl _ (hq _ hp)]
  obtain ⟨p,hp⟩ := hnQ
  have tw : (tag w).val = 0 := (hends p hp).1 ▸ tags _ hp 0 (by omega)
  have th : (tag h).val = k+3 := (hends p hp).2 ▸ tags _ hp _ (by omega)
  have xl (x : X) : (tag x.val).val = 1 ∧ G.Adj w x.val := by
    obtain ⟨q,hq',he⟩ := mem_image.mp x.property
    change pt q 1 = x.val at he; rw [← he]
    exact ⟨tags _ (hT hq') _ (by omega),(hends _ (hT hq')).1 ▸ hw _ (hq _ (hT hq')) 0 (by omega)⟩
  have yr (y : Y) : (tag y.val).val = k+2 ∧ G.Adj h y.val := by
    obtain ⟨q,hq',he⟩ := mem_image.mp y.property
    change pt q (k+2) = y.val at he; rw [← he]
    exact ⟨tags _ (hT hq') _ (by omega),(hends _ (hT hq')).2 ▸ (hw _ (hq _ (hT hq')) (k+2) (by omega)).symm⟩
  let mv (e : E) (i : Fin k) := mid (pick e).val i
  have mt (e : E) (i : Fin k) : (tag (mv e i)).val = i+2 := tags _ (hT (pick e).property) _ (by omega)
  have mi : Function.Injective (fun z : E × Fin k => mv z.1 z.2) := by
    rintro ⟨e,i⟩ ⟨f,j⟩ he
    change mv e i = mv f j at he
    have eq := congrArg (fun x => (tag x).val) he; rw [mt,mt] at eq
    have : i = j := Fin.ext (by omega); subst j
    have eq := hsep _ (pick e).property _ (pick f).property (Or.inr ⟨i,he⟩)
    exact Prod.ext (Subtype.ext ((spec e).symm.trans ((congrArg pair (Subtype.ext eq)).trans (spec f)))) rfl
  let apex (b : Bool) := if b then h else w
  have ai : Function.Injective apex := by
    intro a b he; cases a <;> cases b <;> simp_all [apex]
  let L : Link G c k := {
    X := X, Y := Y, edges := E, apex := apex, left := Subtype.val, right := Subtype.val, mid := mv
    spokeL := fun x => (xl x).2, spokeR := fun y => (yr y).2
    path := by
      intro e; have hc := chain_seq (k := k) (walk_seg (hw _ (hq _ (hT (pick e).property))) (o := 1) (j := k+1) (by omega))
      simpa [pt_seg,lspec,rspec,show 1+(k+1)=k+2 by omega,show ∀ i : Fin k, 1+(i.val+1)=i.val+2 by intro i; omega, mv,mid,show ∀ i : Fin k, i.val+1 ≤ k+1 by intro i; omega] using hc
    inj := by
      apply ai.sumElim
      · apply Subtype.val_injective.sumElim
        · exact Subtype.val_injective.sumElim mi (by rintro y ⟨e,i⟩ he; have hy := (yr y).1; have hm := mt e i; change y.val = mv e i at he; rw [he] at hy; have := i.isLt; omega)
        · rintro x (y | ⟨e,i⟩) he
          · change x.val = y.val at he; have hx := (xl x).1; have hy := (yr y).1; rw [he] at hx; omega
          · change x.val = mv e i at he; have hx := (xl x).1; have hm := mt e i; rw [he] at hx; omega
      · rintro b (x | y | ⟨e,i⟩) he
        all_goals cases b <;> simp only [apex,Bool.false_eq_true,if_false,if_true,Sum.elim_inl,Sum.elim_inr] at he
        all_goals first | have ht' := (xl x).1 | have ht' := (yr y).1 | have ht' := mt e i
        all_goals rw [← he] at ht'; omega }
  refine ⟨L, ?_, ?_⟩
  · change Fintype.card X + Fintype.card Y ≤ 2*D
    rw [Fintype.card_coe,Fintype.card_coe,two_mul]
    apply Nat.add_le_add
    · exact (card_le_card (t := G.neighborFinset w) (fun x hx => (G.mem_neighborFinset _ _).mpr (xl ⟨x,hx⟩).2)).trans ((G.card_neighborFinset_eq_degree _).le.trans (hdeg _))
    · exact (card_le_card (t := G.neighborFinset h) (fun y hy => (G.mem_neighborFinset _ _).mpr (yr ⟨y,hy⟩).2)).trans ((G.card_neighborFinset_eq_degree _).le.trans (hdeg _))
  · have he : E.card = T.card := by simp [E,card_image_of_injOn pair_inj.injOn]
    change _ ≤ _ * (_ * E.card); rw [he]; exact (by simpa using hbig : P.card ≤ (Fintype.card V*Fintype.card V)*Q.card).trans (Nat.mul_le_mul_left _ hsize)
end
end ET.LinkProof
