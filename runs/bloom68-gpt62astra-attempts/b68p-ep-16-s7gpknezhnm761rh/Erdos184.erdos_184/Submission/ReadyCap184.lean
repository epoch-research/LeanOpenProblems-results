import Submission.ReadyClip184

/-! Greedy endpoint allocation. Full vertices are defined by the counts of
the list already retained and stay full as the list is extended. -/
namespace EG184.Readying
set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P}

def endpoints (ps : List (Ribbon V)) := ps.map Ribbon.start ++ ps.map Ribbon.stop
noncomputable def cnt (ps : List (Ribbon V)) (x : V) := (endpoints ps).count x
noncomputable def full (c : ℕ) (ps : List (Ribbon V)) := (endpoints ps).toFinset.filter fun x => c ≤ cnt ps x

theorem mem_full {c : ℕ} (hc : 0 < c) (ps : List (Ribbon V)) (x : V) : x ∈ full c ps ↔ c ≤ cnt ps x := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h; exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.count_pos_iff.mp (hc.trans_le h)),h⟩

theorem full_small (c : ℕ) (ps : List (Ribbon V)) : c*(full c ps).card ≤ 2*ps.length := calc
  _ = ∑ _x ∈ full c ps, c := by simp [mul_comm]
  _ ≤ ∑ x ∈ full c ps, cnt ps x := Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2
  _ ≤ ∑ x ∈ (endpoints ps).toFinset, cnt ps x := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
  _ = 2*ps.length := by simpa [cnt,endpoints,two_mul] using Multiset.toFinset_sum_count_eq (endpoints ps : Multiset V)

@[simp] theorem cnt_append (ps qs : List (Ribbon V)) (x : V) : cnt (ps++qs) x = cnt ps x + cnt qs x := by
  simp only [cnt,endpoints,List.map_append,List.count_append]; omega

@[simp] theorem cnt_nil (x : V) : cnt [] x = 0 := rfl

theorem cnt_one (p : Ribbon V) (x : V) : cnt [p] x = (if p.start = x then 1 else 0) + (if p.stop = x then 1 else 0) := by
  classical
  by_cases h : p.start = x <;> by_cases h' : p.stop = x <;> simp [cnt,endpoints,h,h']

theorem slice_ink {ps qs : List (Ribbon V)} (h : ∀ q ∈ qs, ∃ p ∈ ps, Slice q p) : ink qs ⊆ ink ps := by
  intro e he; obtain ⟨q,hq,he⟩ := mem_ink.mp he; obtain ⟨p,hp,hs⟩ := h q hq
  exact mem_ink.mpr ⟨p,hp,hs.edges he⟩

theorem cap_family {c : ℕ} (hc : 0 < c) (D : Family F) :
    ∃ (T : Family F) (E : Finset (Sym2 V)),
      (∀ q ∈ T.rs, ∃ p ∈ D.rs, Slice q p) ∧ E ⊆ ink D.rs ∧
      (∀ e ∈ ink D.rs, e ∈ E ∪ ink T.rs ∨ Hit (full c T.rs) e) ∧
      T.rs.length ≤ D.rs.length ∧ E.card ≤ 2*D.rs.length ∧ ∀ x, cnt T.rs x ≤ c := by
  classical
  obtain ⟨rs,hg,hd⟩ := D
  induction rs with
  | nil => exact ⟨⟨[],by simp,by simp⟩,∅,by simp,by simp,by simp,by simp,by simp,by simp⟩
  | cons p ps ih =>
    obtain ⟨dp,hd⟩ := (disj_cons _ _).mp hd
    have gp := hg p List.mem_cons_self
    obtain ⟨T,E,sT,eT,cT,lT,nT,bT⟩ := ih (fun q hq => hg q (by simp [hq])) hd
    change T.rs.length ≤ ps.length at lT
    change E.card ≤ 2*ps.length at nT
    let X := full c T.rs
    obtain ⟨qs,K,shape,cov,subK,nK⟩ := clip X p
    have hs : ∀ q ∈ qs, Slice q p ∧ q.run ≠ [] := by
      rcases shape with rfl | ⟨q,rfl,hs,hn,_⟩ <;> simp [*]
    have subQ : ink qs ⊆ p.edges := by
      intro e he; obtain ⟨q,hq,he⟩ := mem_ink.mp he; exact (hs q hq).1.edges he
    have dq : (qs.map Ribbon.edges).Pairwise Disjoint := by rcases shape with rfl | ⟨q,rfl,_⟩ <;> simp
    let U : Family F := ⟨qs ++ T.rs, fun q hq => (List.mem_append.mp hq).elim
        (fun h => (hs q h).1.ok gp (hs q h).2) (T.good q),disj_append dq T.disj (dp.mono subQ (slice_ink sT))⟩
    have inc : X ⊆ full c U.rs := by
      intro x hx; rw [mem_full hc] at hx ⊢; change c ≤ cnt (qs++T.rs) x; rw [cnt_append]; omega
    have upgrade {e : Sym2 V} : Hit X e → Hit (full c U.rs) e := by
      rintro ⟨x,hx,he⟩; exact ⟨x,inc hx,he⟩
    refine ⟨U,K∪E,?_,?_,?_,?_,?_,?_⟩
    · intro q hq; rcases List.mem_append.mp hq with h | h
      · exact ⟨p,by simp,(hs q h).1⟩
      · obtain ⟨v,hv,hs⟩ := sT q h; exact ⟨v,by simp [hv],hs⟩
    · rw [ink_cons]; exact Finset.union_subset_union subK eT
    · intro e he; rcases Finset.mem_union.mp (ink_cons .. ▸ he) with hp | hps
      · refine (cov e hp).imp (fun h => ?_) upgrade
        change e ∈ (K ∪ E) ∪ ink (qs ++ T.rs); rw [ink_append]
        exact Finset.union_subset_union Finset.subset_union_left Finset.subset_union_left h
      · refine (cT e hps).imp (fun h => ?_) upgrade
        change e ∈ (K ∪ E) ∪ ink (qs ++ T.rs); rw [ink_append]
        exact Finset.union_subset_union Finset.subset_union_right Finset.subset_union_right h
    · change (qs++T.rs).length ≤ (p::ps).length; have : qs.length ≤ 1 := by rcases shape with rfl | ⟨q,rfl,_⟩ <;> simp
      simp only [List.length_cons,List.length_append]; omega
    · have := Finset.card_union_le K E; change _ ≤ 2*(p::ps).length; simp only [List.length_cons]; omega
    · intro x; change cnt (qs++T.rs) x ≤ c; rw [cnt_append]
      rcases shape with rfl | ⟨q,rfl,sq,nq,free₁,free₂⟩
      · simpa using bT x
      · have hn := distinct_ends (sq.word.nodup gp.simple) nq
        have at₁ : cnt T.rs q.start < c := lt_of_not_ge (fun h => free₁ ((mem_full hc ..).mpr h))
        have at₂ : cnt T.rs q.stop < c := lt_of_not_ge (fun h => free₂ ((mem_full hc ..).mpr h))
        rw [cnt_one]; by_cases h : q.start = x <;> by_cases h' : q.stop = x <;> simp_all <;> omega

end EG184.Readying
