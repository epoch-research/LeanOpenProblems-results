import Submission.ReadyWord184

/-! Excise marked excursions. The cost is charged to a duplicate-free list
of actual regular trips, not to (number of paths) times the bad-set size. -/
namespace EG184.Readying
set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P}

def regList (p : Ribbon V) := if p.flag.isSome then p.trips else []

theorem reg_sub (p : Ribbon V) : regList p ⊆ p.trips := by unfold regList; split <;> simp

theorem reg_slice {p q : Ribbon V} (h : Slice q p) : regList q ⊆ regList p := by
  unfold regList; rw [h.flag]; split <;> simp [h.trips]

@[simp] theorem regLists_set (ps : List (Ribbon V)) : (ps.flatMap regList).toFinset = regularTrips ps := by
  have h : ps.flatMap regList = (ps.filter (fun p => p.flag.isSome)).flatMap Ribbon.trips := by
    induction ps with
    | nil => rfl
    | cons p ps ih => by_cases h : p.flag.isSome <;> simp [regList,h,ih]
  exact congrArg List.toFinset h

theorem trips_nodup (p : Ribbon V) (hs : p.word.Nodup) : p.trips.Nodup := by
  obtain ⟨f,x,r⟩ := p
  induction r generalizing x with
  | nil => simp [Ribbon.trips,Ribbon.tripSeq]
  | cons v r ih =>
    obtain ⟨l,z⟩ := v
    apply List.nodup_cons.mpr; refine ⟨?_,ih z hs.of_cons.of_cons⟩
    exact fun h => (List.nodup_cons.mp hs).1 (List.mem_cons_of_mem l (end_mem_word (arm_mem ⟨f,z,r⟩ h)).1)

theorem regLists_nodup (ps : List (Ribbon V)) (hs : ∀ p ∈ ps, p.word.Nodup)
    (hd : (ps.map Ribbon.edges).Pairwise Disjoint) : (ps.flatMap regList).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨d,hd⟩ := (disj_cons _ _).mp hd
    rw [List.flatMap_cons,List.nodup_append]; refine ⟨?_,ih (fun q hq => hs q (by simp [hq])) hd,?_⟩
    · unfold regList; split; exact trips_nodup p (hs p (by simp)); exact List.nodup_nil
    · rintro a ha b hb rfl
      obtain ⟨q,hq,ha'⟩ := List.mem_flatMap.mp hb
      exact Finset.disjoint_left.mp d (arm_mem p (reg_sub p ha)) (mem_ink.mpr ⟨q,hq,arm_mem q (reg_sub q ha')⟩)

private theorem trip_break (f : Option Bool) (x : V) (r : List (V × V)) {a : Tri V}
    (ha : a ∈ Ribbon.tripSeq x r) : ∃ r₁ l z r₂, r = r₁ ++ (l,z)::r₂ ∧ a = ((Ribbon.mk f x r₁).stop,l,z) := by
  induction r generalizing x with
  | nil => simp [Ribbon.tripSeq] at ha
  | cons v r ih =>
    obtain ⟨l,z⟩ := v; rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨[],l,z,r,rfl,rfl⟩
    · obtain ⟨b,m,y,c,rfl,h⟩ := ih z ha
      exact ⟨(l,z)::b,m,y,c,rfl,by rwa [stop_cons]⟩

private noncomputable def marks (bad : Finset (Tri V)) (s : List (Tri V)) := (s.filter (fun a => a ∈ bad)).length

private theorem shards (bad : Finset (Tri V)) (p : Ribbon V) (hs : p.word.Nodup) :
    ∃ ps : List (Ribbon V), ∃ E : Finset (Sym2 V),
      (∀ q ∈ ps, Slice q p ∧ q.run ≠ [] ∧ ∀ a ∈ regList q, a ∉ bad) ∧
      (ps.map Ribbon.edges).Pairwise Disjoint ∧ E ∪ ink ps = p.edges ∧
      ps.length ≤ 1 + marks bad (regList p) ∧ E.card ≤ 2 * marks bad (regList p) := by
  classical
  induction n : p.run.length using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases h : ∃ a ∈ regList p, a ∈ bad
    · obtain ⟨a,ha,hbad⟩ := h
      have hf : p.flag.isSome := by by_contra hn; simp [regList,hn] at ha
      obtain ⟨f,x,r⟩ := p
      obtain ⟨b,l,z,c,rfl,rfl⟩ := trip_break f x r (reg_sub _ ha)
      let u : Ribbon V := ⟨f,x,b⟩
      let v : Ribbon V := ⟨f,z,c⟩
      let w := nextRun u ((l,z)::c)
      have wu : Slice u (extRun u ((l,z)::c)) := cut_left ..
      have ww : Slice w (extRun u ((l,z)::c)) := cut_right ..
      have vw : Slice v w := cut_right (Ribbon.mk f u.stop [(l,z)]) c
      obtain ⟨ps,E,ph,pd,pe,pl,pc⟩ := ih _ (by simp [u] at *; omega) u (wu.word.nodup hs) rfl
      obtain ⟨qs,K,qh,qd,qe,ql,qc⟩ := ih _ (by simp [v] at *; omega) v ((vw.trans ww).word.nodup hs) rfl
      have hD := disjoint_cut u ((l,z)::c) hs
      have hE : ink ps ⊆ u.edges := pe ▸ Finset.subset_union_right
      have hK : ink qs ⊆ v.edges := qe ▸ Finset.subset_union_right
      have hh : f.isSome := hf
      have tally : marks bad (regList (extRun u ((l,z)::c))) = marks bad (regList u) + (1 + marks bad (regList v)) := by
        simp only [regList,show (extRun u ((l,z)::c)).flag = f from rfl,show u.flag = f from rfl,
          show v.flag = f from rfl,hh,if_true,trips_ext,marks,List.filter_append,List.length_append]
        change _ + (( (u.stop,l,z) :: v.trips).filter _).length = _
        change (u.stop,l,z) ∈ bad at hbad
        simp [hbad,add_comm]
      refine ⟨ps++qs,(E ∪ K) ∪ {s(u.stop,l),s(l,z)},?_,disj_append pd qd (hD.mono hE (hK.trans vw.edges)),?_,?_,?_⟩
      · intro q hq; rcases List.mem_append.mp hq with hp | hq
        · exact ⟨(ph q hp).1.trans wu,(ph q hp).2⟩
        · exact ⟨(qh q hq).1.trans (vw.trans ww),(qh q hq).2⟩
      · change _ = (extRun u ((l,z)::c)).edges
        rw [ink_append,edges_ext]; change _ = u.edges ∪ (Ribbon.mk f u.stop ((l,z)::c)).edges
        rw [edges_cons,← pe]; change _ = (E ∪ ink ps) ∪ insert _ (insert _ v.edges)
        rw [← qe]; ext e; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      · change _ ≤ 1 + marks bad (regList (extRun u ((l,z)::c))); rw [tally,List.length_append]; omega
      · change _ ≤ 2 * marks bad (regList (extRun u ((l,z)::c))); rw [tally]
        have := Finset.card_union_le E K
        have := Finset.card_union_le (E ∪ K) ({s(u.stop,l),s(l,z)} : Finset _)
        have := Finset.card_le_two (a := s(u.stop,l)) (b := s(l,z)); omega
    · push Not at h
      by_cases hr : p.run = []
      · refine ⟨[],∅,by simp,by simp,?_,by simp,by simp⟩
        simp [Ribbon.edges,Ribbon.word,hr,edgeListSet,lineEdges]
      · exact ⟨[p],∅,by simpa using And.intro (Slice.refl p) (And.intro hr h),by simp,by simp,by simp,by simp⟩

/-- Split the entire family, leaving exceptional ribbons unchanged. No
marked excursion pays twice, by simplicity within and disjointness across ribbons. -/
theorem cut_family (D : Family F) (bad : Finset (Tri V)) :
    ∃ (C : Family F) (E : Finset (Sym2 V)),
      (∀ q ∈ C.rs, ∃ p ∈ D.rs, Slice q p) ∧ (∀ q ∈ C.rs, ∀ a ∈ regList q, a ∉ bad) ∧
      E ∪ ink C.rs = ink D.rs ∧ C.rs.length ≤ D.rs.length + bad.card ∧ E.card ≤ 2*bad.card := by
  classical
  let ps := D.rs
  have hg := D.good; have hd := D.disj
  have aux (rs : List (Ribbon V)) (g : ∀ p ∈ rs, RibbonOK F p) (d : (rs.map Ribbon.edges).Pairwise Disjoint) :
      ∃ (C : Family F) (E : Finset (Sym2 V)), (∀ q ∈ C.rs, ∃ p ∈ rs, Slice q p) ∧ (∀ q ∈ C.rs, ∀ a ∈ regList q, a ∉ bad) ∧
      E ∪ ink C.rs = ink rs ∧ C.rs.length ≤ rs.length + marks bad (rs.flatMap regList) ∧ E.card ≤ 2*marks bad (rs.flatMap regList) := by
    induction rs with
    | nil => exact ⟨⟨[],by simp,by simp⟩,∅,by simp,by simp,by simp,by simp,by simp⟩
    | cons p rs ih =>
      obtain ⟨d,hd⟩ := (disj_cons _ _).mp d
      obtain ⟨C,E,hC,cC,eC,lC,sC⟩ := ih (fun q hq => g q (by simp [hq])) hd
      have gp := g p List.mem_cons_self
      obtain ⟨qs,K,qh,qd,qe,ql,qc⟩ := shards bad p gp.simple
      have dq := disj_append qd C.disj (d.mono (qe ▸ Finset.subset_union_right) (eC ▸ Finset.subset_union_right))
      have gq : ∀ q ∈ qs ++ C.rs, RibbonOK F q := by
        intro q hq; rcases List.mem_append.mp hq with h | h
        · exact (qh q h).1.ok gp (qh q h).2.1
        · exact C.good q h
      refine ⟨⟨qs++C.rs,gq,dq⟩,K∪E,?_,?_,?_,?_,?_⟩
      · intro q h; rcases List.mem_append.mp h with h | h
        · exact ⟨p,by simp,(qh q h).1⟩
        · obtain ⟨v,hv,h⟩ := hC q h; exact ⟨v,by simp [hv],h⟩
      · intro q h; exact (List.mem_append.mp h).elim (fun h => (qh q h).2.2) (cC q)
      · change _ ∪ ink (qs ++ C.rs) = _; rw [ink_append,ink_cons,← qe,← eC]; ac_rfl
      · change (qs++C.rs).length ≤ _; simp only [List.length_append,List.length_cons,List.flatMap_cons,marks,List.filter_append,List.length_append] at *; omega
      · have := Finset.card_union_le K E; simp only [List.flatMap_cons,marks,List.filter_append,List.length_append] at *; omega
  obtain ⟨C,E,h,c,e,l,w⟩ := aux D.rs hg hd
  have nd := regLists_nodup D.rs (fun p hp => (hg p hp).simple) hd
  have le : marks bad (D.rs.flatMap regList) ≤ bad.card := by
    unfold marks; rw [← List.toFinset_card_of_nodup (nd.filter _)]
    exact Finset.card_le_card fun a ha => of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
  exact ⟨C,E,h,c,e,by omega,by omega⟩

end EG184.Readying
