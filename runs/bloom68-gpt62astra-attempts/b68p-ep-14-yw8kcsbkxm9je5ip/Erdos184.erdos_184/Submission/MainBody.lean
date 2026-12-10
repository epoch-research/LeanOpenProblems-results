import Submission.Jobs
import Submission.SmallCover

/-!
# Preparing monochromatic body paths

Trim each path of a Lovász partition between its first and last available
terminals. The two cuts cost at most two single edges. All other discarded
edges meet a terminal whose endpoint capacity has been exhausted.
-/

namespace EG184.Local

/-- Isolate the interval from the first to the last ready vertex, inclusive. -/
private lemma ready_block (ready : ℕ → Prop) (w : Word) :
    (∀ x ∈ w, ¬ready x) ∨ ∃ l p r : Word, w = l ++ p ++ r ∧
      (∀ x ∈ l, ¬ready x) ∧ (∀ x ∈ r, ¬ready x) ∧ p ≠ [] ∧
      ready (p.headD 0) ∧ ready (p.getLastD 0) := by
  induction w with
  | nil => exact .inl (by simp)
  | cons a w ih =>
    by_cases ha : ready a
    · rcases ih with h | ⟨l,p,r,rfl,_,hr,hne,_,ht⟩
      · exact .inr ⟨[],[a],w,rfl,by simp,h,by simp,ha,ha⟩
      · refine .inr ⟨[],(a :: l) ++ p,r,rfl,by simp,hr,by simp,ha,?_⟩
        simpa only [List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ hne] using ht
    · rcases ih with h | ⟨l,p,r,rfl,hl,hr,hp⟩
      · exact .inl (List.forall_mem_cons.mpr ⟨ha,h⟩)
      · exact .inr ⟨a :: l,p,r,rfl,List.forall_mem_cons.mpr ⟨ha,hl⟩,hr,hp⟩

/-- Concatenating two vertex lists adds at most one crossing edge. -/
private lemma edges_at_join (u v : Word) : ∃ s : List Edge, s.length ≤ 1 ∧
    wordEdges (u ++ v) = wordEdges u ++ s ++ wordEdges v := by
  induction u with
  | nil => exact ⟨[],by decide,rfl⟩
  | cons a u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => exact ⟨[],by decide,rfl⟩
      | cons b _ => exact ⟨[s(a,b)],by simp,rfl⟩
    | cons b _ =>
      obtain ⟨s,hs,he⟩ := ih
      exact ⟨s,hs,congrArg (s(a,b) :: ·) he⟩

private lemma mem_word_of_mem_edge {w : Word} {e : Edge} (he : e ∈ wordEdges w)
    {x : ℕ} (hx : x ∈ e) : x ∈ w := by
  induction w using List.twoStepInduction with
  | nil => cases he
  | singleton a => cases he
  | cons_cons a b t _ ih =>
    rcases List.mem_cons.mp he with rfl | ht
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (ih b ht)

/-- `p` may be empty or a singleton; in those cases it contributes no edge.
Outside `p` only its two seams can contain a ready vertex. -/
private lemma trim_path (ready : ℕ → Prop) (w : Word) :
    ∃ (p : Word) (X : Edges), p.Sublist w ∧ (wordEdges p).Sublist (wordEdges w) ∧
      (2 ≤ p.length → ready (p.headD 0) ∧ ready (p.getLastD 0)) ∧ X.card ≤ 2 ∧
      ∀ e ∈ wordEdges w, e ∈ wordEdges p ∨ e ∈ X ∨ ∀ x ∈ e, ¬ready x := by
  rcases ready_block ready w with h | ⟨l,p,r,rfl,hl,hr,_,hf,ht⟩
  · exact ⟨[],∅,List.nil_sublist _,List.nil_sublist _,by simp,by simp,
      fun _ he => .inr (.inr (fun x hx => h x (mem_word_of_mem_edge he hx)))⟩
  obtain ⟨s₁,h₁,e₁⟩ := edges_at_join l p
  obtain ⟨s₂,h₂,e₂⟩ := edges_at_join (l ++ p) r
  refine ⟨p,(s₁ ++ s₂).toFinset,(List.sublist_append_right ..).trans (List.sublist_append_left ..),
    ?_,fun _ => ⟨hf,ht⟩,?_,?_⟩
  · rw [e₂,e₁]
    exact List.sublist_append_of_sublist_left (List.sublist_append_of_sublist_left (List.sublist_append_right ..))
  · exact (List.toFinset_card_le _).trans (by rw [List.length_append]; omega)
  · intro e he
    rw [e₂,e₁] at he
    simp only [List.mem_append] at he
    rcases he with (((h | h) | h) | h) | h
    · exact .inr (.inr (fun x hx => hl x (mem_word_of_mem_edge h hx)))
    · exact .inr (.inl (List.mem_toFinset.mpr (List.mem_append_left _ h)))
    · exact .inl h
    · exact .inr (.inl (List.mem_toFinset.mpr (List.mem_append_right _ h)))
    · exact .inr (.inr (fun x hx => hr x (mem_word_of_mem_edge h hx)))

private def endLoad (P : List Word) (v : ℕ) : ℕ := (P.flatMap Lovasz.endpoints).count v

private lemma endLoad_cons (p : Word) (P : List Word) (v : ℕ) :
    endLoad (p :: P) v = (Lovasz.endpoints p).count v + endLoad P v := by simp [endLoad]

private lemma endpoints_nodup {V : Finset ℕ} {p : Word} (hp : Lovasz.IsPathWord V p) :
    (Lovasz.endpoints p).Nodup := by
  obtain ⟨hlen,hn,_⟩ := hp
  cases p with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b t =>
      have hm : (a :: b :: t).getLastD 0 ∈ b :: t := by
        simpa only [List.getLastD_cons] using (List.getLastD_mem_cons (l := t) (a := b))
      have hne : a ≠ (a :: b :: t).getLastD 0 := fun h => (List.nodup_cons.mp hn).1 (h ▸ hm)
      exact List.nodup_cons.mpr ⟨fun h => hne (List.mem_singleton.mp h),by simp⟩

/-- Add the segment only if nontrivial. A simple path then charges two
*different* available vertices, so neither one's load overshoots capacity. -/
private lemma add_segment {V T : Finset ℕ} {cap : ℕ} {P : List Word} {p : Word}
    (hg : ∀ q ∈ P, GoodPath V T q) (hload : ∀ v, endLoad P v ≤ cap)
    (hseg : 2 ≤ p.length → GoodPath V T p ∧
      endLoad P (p.headD 0) < cap ∧ endLoad P (p.getLastD 0) < cap) :
    ∃ Q : List Word, (∀ q ∈ Q, GoodPath V T q) ∧
      Q.flatMap wordEdges = wordEdges p ++ P.flatMap wordEdges ∧ Q.length ≤ P.length + 1 ∧
      (∀ v, endLoad P v ≤ endLoad Q v) ∧ ∀ v, endLoad Q v ≤ cap := by
  by_cases hlen : 2 ≤ p.length
  · obtain ⟨hp,hx,hy⟩ := hseg hlen
    refine ⟨p :: P,List.forall_mem_cons.mpr ⟨hp,hg⟩,rfl,le_rfl,
      fun v => by rw [endLoad_cons]; exact Nat.le_add_left ..,?_⟩
    intro v
    rw [endLoad_cons]
    by_cases hv : v ∈ Lovasz.endpoints p
    · have hlt : endLoad P v < cap := by
        rcases List.mem_cons.mp hv with rfl | h
        · exact hx
        · exact List.mem_singleton.mp h ▸ hy
      have hone := List.nodup_iff_count_le_one.mp (endpoints_nodup hp.path) v
      omega
    · simpa only [List.count_eq_zero_of_not_mem hv, zero_add] using hload v
  · have he : wordEdges p = [] := by
      cases p with
      | nil => rfl
      | cons a t => cases t with
        | nil => rfl
        | cons b t => simp at hlen
    exact ⟨P,hg,by rw [he,List.nil_append],by omega,fun _ => le_rfl,hload⟩

/-- The accounting invariant on the processed paths `D`. `P` contains the
retained segments, and `X` contains the exceptional edges at the cuts. -/
private structure Selection (V T : Finset ℕ) (cap : ℕ) (D P : List Word) (X : Edges) : Prop where
  good : ∀ p ∈ P, GoodPath V T p
  sublist : (P.flatMap wordEdges).Sublist (D.flatMap wordEdges)
  count : P.length ≤ D.length
  load : ∀ v, endLoad P v ≤ cap
  few : X.card ≤ 2 * D.length
  account : ∀ e ∈ D.flatMap wordEdges, e ∈ P.flatMap wordEdges ∨ e ∈ X ∨ ∃ v ∈ e, cap ≤ endLoad P v

private lemma select_paths {V T : Finset ℕ} (cap : ℕ) (D : List Word)
    (hp : ∀ p ∈ D, Lovasz.IsPathWord V p)
    (hc : ∀ e ∈ D.flatMap wordEdges, ∃ v ∈ T, v ∈ e) :
    ∃ (P : List Word) (X : Edges), Selection V T cap D P X := by
  induction D with
  | nil => exact ⟨[],∅,⟨by simp,List.Sublist.refl _,le_rfl,by simp [endLoad],by simp,by simp⟩⟩
  | cons w D ih =>
    obtain ⟨P,X,hP⟩ := ih (fun p h => hp p (List.mem_cons_of_mem _ h))
      (fun e h => hc e (List.mem_append_right _ h))
    let ready (v : ℕ) := v ∈ T ∧ endLoad P v < cap
    obtain ⟨p,Y,hpw,hep,hends,hY,hparts⟩ := trim_path ready w
    have hw := hp w List.mem_cons_self
    obtain ⟨Q,hgood,he,hcount,hmono,hload⟩ := add_segment (p := p) hP.good hP.load (by
      intro hlen
      obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hends hlen
      exact ⟨⟨⟨hlen,hpw.nodup hw.2.1,fun v hv => hw.2.2 v (hpw.subset hv)⟩,hx,hy⟩,hx',hy'⟩)
    refine ⟨Q,Y ∪ X,⟨hgood,?_,hcount.trans (Nat.succ_le_succ hP.count),hload,?_,?_⟩⟩
    · rw [he,List.flatMap_cons]; exact hep.append hP.sublist
    · have hX := hP.few
      have hu := Finset.card_union_le Y X
      simp only [List.length_cons]; omega
    · intro e hm
      rw [he,List.mem_append,Finset.mem_union]
      rcases List.mem_append.mp hm with hw | hd
      · rcases hparts e hw with h | h | h
        · exact .inl (.inl h)
        · exact .inr (.inl (.inl h))
        · obtain ⟨v,hv,hev⟩ := hc e hm
          have hfull : cap ≤ endLoad P v := Nat.le_of_not_gt (fun hlt => h v hev ⟨hv,hlt⟩)
          exact .inr (.inr ⟨v,hev,hfull.trans (hmono v)⟩)
      · rcases hP.account e hd with h | h | ⟨v,hev,hfull⟩
        · exact .inl (.inr h)
        · exact .inr (.inl (.inr h))
        · exact .inr (.inr ⟨v,hev,hfull.trans (hmono v)⟩)

/-- There are only two units of endpoint load per retained path. -/
private lemma full_charge {cap : ℕ} (F : Finset ℕ) (P : List Word)
    (hF : ∀ v ∈ F, cap ≤ endLoad P v) : F.card * cap ≤ 2 * P.length := by
  have counts (l : List ℕ) : (∑ v ∈ F, l.count v) ≤ l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons,List.count_cons,beq_iff_eq,Finset.sum_add_distrib,Finset.sum_ite_eq]
      split <;> omega
  calc
    _ = ∑ _v ∈ F, cap := by simp
    _ ≤ ∑ v ∈ F, endLoad P v := Finset.sum_le_sum hF
    _ ≤ (P.flatMap Lovasz.endpoints).length := counts _
    _ = 2 * P.length := by simp [List.length_flatMap, Lovasz.endpoints, Nat.mul_comm]

set_option exponentiation.threshold 1100
private lemma full_pow_bound {t n f : ℕ} (ht : 1000 ≤ t) (hlo : t^1000 ≤ n) (hhi : n ≤ 2*t^1000)
    (h : f * t^950 ≤ 2*n) : f^5 ≤ n := by
  have ht' : 0 < t := by omega
  have hsize : f ≤ 4 * t^50 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos ht' 950)
    calc
      _ ≤ 2*n := h
      _ ≤ 4*t^1000 := by omega
      _ = (4*t^50)*t^950 := by rw [Nat.mul_assoc, ← pow_add]
  have hsize' : f ≤ t^51 := calc
    f ≤ 4*t^50 := hsize
    _ ≤ t*t^50 := Nat.mul_le_mul_right _ (by omega)
    _ = t^51 := (pow_succ' t 50).symm
  calc
    _ ≤ (t^51)^5 := Nat.pow_le_pow_left hsize' 5
    _ = t^255 := (pow_mul t 51 5).symm
    _ ≤ t^1000 := Nat.pow_le_pow_right ht' (by decide : 255 ≤ 1000)
    _ ≤ n := hlo

private lemma tag_eq_ends {tag : ℕ → ℕ} {B : Edges} (ht : ∀ x y, s(x,y) ∈ B → tag x = tag y)
    (p : Word) (he : ∀ e ∈ wordEdges p, e ∈ B) : tag (p.headD 0) = tag (p.getLastD 0) := by
  induction p using List.twoStepInduction with
  | nil => rfl
  | singleton _ => rfl
  | cons_cons a b t _ ih =>
    exact (ht a b (he _ List.mem_cons_self)).trans (ih b (fun e hm => he e (List.mem_cons_of_mem _ hm)))

private lemma jobWords_map_one (P : List Word) : jobWords (P.map Job.one) = P := by
  induction P with
  | nil => rfl
  | cons p P ih => exact congrArg (p :: ·) ih

/-- Pay for exceptional waste edges singly, and the rest by the small-cover theorem. -/
private lemma waste_cost {A F : Finset ℕ} {W X : Edges} (hFA : F ⊆ A) (hs : Supported A W)
    (hl : Loopless W) (hc : ∀ e ∈ W, e ∈ X ∨ ∃ v ∈ F, v ∈ e) (hpow : F.card^5 ≤ A.card) :
    cost W ≤ X.card + 10 * A.card := by
  have hcov : Covers F (W \ X) := fun e he =>
    (hc e (Finset.mem_sdiff.mp he).1).resolve_left (Finset.mem_sdiff.mp he).2
  have hrest := SmallCover.cost_le_linear_of_pow_five_le hFA
    (Supported.mono hs (Finset.Subset.refl _) Finset.sdiff_subset) (Loopless.mono hl Finset.sdiff_subset) hcov hpow
  have h := cost_split (Finset.inter_subset_left : W ∩ X ⊆ W)
  rw [Finset.sdiff_inter_self_left] at h
  exact h.trans (Nat.add_le_add ((cost_le_card _).trans (Finset.card_le_card Finset.inter_subset_right)) hrest)

/-- Prepare the main body as single-path jobs with like-tagged terminals.
Only `V` must lie in `A`; the terminal cover `T` may also contain unrelated vertices. -/
theorem prepare_main_body {t : ℕ} (ht : 1000 ≤ t) {A V T : Finset ℕ} {B : Edges} {tag : ℕ → ℕ}
    (hlo : t^1000 ≤ A.card) (hhi : A.card ≤ 2*t^1000) (hVA : V ⊆ A)
    (hs : Supported V B) (hl : Loopless B) (hc : Covers T B)
    (htag : ∀ x y, s(x,y) ∈ B → tag x = tag y) :
    ∃ J : List Job, Prepared V T tag B J A.card (t^950) (20*A.card) := by
  obtain ⟨D,hD,hB,hbound⟩ := Lovasz.path_partition V B hs hl
  have hlen : D.length ≤ A.card := by
    have := Finset.card_filter_le V (fun x => Even (Lovasz.degree B x))
    have := Finset.card_le_card hVA
    omega
  have hmem (e : Edge) : e ∈ D.flatMap wordEdges ↔ e ∈ B := by
    change e ∈ (↑(D.flatMap wordEdges) : Multiset Edge) ↔ e ∈ B.val
    rw [hB]
  obtain ⟨P,X,hP⟩ := select_paths (t^950) D hD (fun e he => hc e ((hmem e).mp he))
  have hn : (D.flatMap wordEdges).Nodup := Multiset.coe_nodup.mp (hB ▸ B.nodup)
  have hsub {e : Edge} (he : e ∈ P.flatMap wordEdges) : e ∈ B := (hmem e).mp (hP.sublist.subset he)
  have hcnt := hP.count.trans hlen
  refine ⟨P.map Job.one,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    exact ⟨hP.good p hp,tag_eq_ends htag p (fun _ he => hsub (List.mem_flatMap.mpr ⟨p,hp,he⟩))⟩
  · rw [jobList,jobWords_map_one]; exact hP.sublist.nodup hn
  · rw [jobEdges,jobList,jobWords_map_one]; exact fun _ he => hsub (List.mem_toFinset.mp he)
  · rwa [jobWords_map_one]
  · intro v; rw [jobLoad,jobWords_map_one]; exact hP.load v
  · rw [jobEdges,jobList,jobWords_map_one]
    let W := B \ (P.flatMap wordEdges).toFinset
    let F := A.filter fun v => t^950 ≤ endLoad P v
    have hpow : F.card^5 ≤ A.card := full_pow_bound ht hlo hhi <|
      (full_charge F P (fun _ hv => (Finset.mem_filter.mp hv).2)).trans (Nat.mul_le_mul_left 2 hcnt)
    have hcase (e : Edge) (he : e ∈ W) : e ∈ X ∨ ∃ v ∈ F, v ∈ e := by
      obtain ⟨hb,hnot⟩ := Finset.mem_sdiff.mp he
      rcases (hP.account e ((hmem e).mpr hb)).resolve_left (fun hp => hnot (List.mem_toFinset.mpr hp))
        with hx | ⟨v,hv,hfull⟩
      · exact .inl hx
      · exact .inr ⟨v,Finset.mem_filter.mpr ⟨hVA (hs e hb v hv),hfull⟩,hv⟩
    have hw : cost W ≤ X.card + 10 * A.card := waste_cost (Finset.filter_subset .. : F ⊆ A)
      (Supported.mono hs hVA (Finset.sdiff_subset : W ⊆ B)) (Loopless.mono hl Finset.sdiff_subset) hcase hpow
    have hX := hP.few.trans (Nat.mul_le_mul_left 2 hlen)
    change cost W ≤ 20 * A.card
    omega

end EG184.Local
