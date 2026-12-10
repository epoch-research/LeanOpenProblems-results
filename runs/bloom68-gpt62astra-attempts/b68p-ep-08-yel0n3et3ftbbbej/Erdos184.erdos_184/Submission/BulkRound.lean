import Submission.BulkPaths

/-! One hub-routed cycle per round. A maximal open chain of long base paths obstructs every
further long path off the chain. Vertices of high *spent connector degree* are excluded from
the base for the whole round, so there is no endpoint-load assignment or trimming step. -/
namespace EG.Bulk
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private lemma join_left {r : V → V → Prop} {Q T : List V} (hn : Q ≠ [])
    (hq : Q.IsChain r) (ht : (Q.getLast hn :: T).IsChain r) : (Q ++ T).IsChain r := by
  apply hq.append ht.tail
  intro x hx y hy
  rw [List.getLast?_eq_some_getLast hn] at hx
  obtain rfl : x = Q.getLast hn := (Option.mem_some_iff.mp hx).symm
  exact ht.rel_head? hy

omit [DecidableEq V] in
private lemma join_lists {r : V → V → Prop} {Q I T : List V} (hn : Q ≠ []) (hm : T ≠ [])
    (hq : Q.IsChain r) (ht : T.IsChain r)
    (hi : (Q.getLast hn :: (I ++ [T.head hm])).IsChain r) : (Q ++ I ++ T).IsChain r := by
  obtain ⟨b,t,rfl⟩ := List.exists_cons_of_ne_nil hm
  apply List.isChain_split.mpr ⟨?_, ht⟩
  simpa only [List.append_assoc, List.head_cons] using join_left hn hq hi

private lemma close_list {Q I : List V} {F : ES V} (hn : Q ≠ []) (hq : Q.IsChain (link F))
    (hi : (Q.getLast hn :: (I ++ [Q.head hn])).IsChain (link F)) : cyclicEdges (Q ++ I) ⊆ F := by
  have hc : ((Q ++ I) ++ [Q.head hn]).IsChain (link F) := by
    simpa only [List.append_assoc] using join_left hn hq hi
  refine cyclicEdges_subset_iff.mpr ⟨hc.left_of_append, ?_⟩
  intro a b ha hb
  rw [List.head?_append_of_ne_nil _ hn, List.head?_eq_some_head hn] at hb
  cases Option.some.inj hb
  exact (List.isChain_append.mp hc).2.2 a ha (Q.head hn) (by simp)

private lemma nodup_join {Q I : List V} {U : Finset V} (hq : Q.Nodup) (hi : I.Nodup)
    (hvs : ∀ v ∈ I, v ∈ U ∧ v ∉ Q.toFinset ∩ U) : (Q ++ I).Nodup := by
  apply List.nodup_append.mpr ⟨hq,hi,?_⟩
  rintro v hv w hw rfl
  exact (hvs v hw).2 (mem_inter.mpr ⟨List.mem_toFinset.mpr hv,(hvs v hw).1⟩)

private lemma hub_count_append (Q I : List V) (U : Finset V) :
    ((Q ++ I).toFinset ∩ U).card ≤ (Q.toFinset ∩ U).card + I.length := by
  rw [List.toFinset_append, union_inter_distrib_right]
  exact (card_union_le ..).trans (Nat.add_le_add_left ((card_le_card inter_subset_left).trans I.toFinset_card_le) _)

private structure Laid (W : Finset V) (F : ES V) (U bad : Finset V) (L d : ℕ) (Q : List V) : Prop
    extends Plain W F Q where
  ne : Q ≠ []
  start : Q.head ne ∈ W \ (U ∪ bad)
  finish : Q.getLast ne ∈ W \ (U ∪ bad)
  budget : ∃ k : ℕ, 0 < k ∧ k*L ≤ Q.length ∧ (Q.toFinset ∩ U).card + d ≤ k*d

private lemma base_inter {W U bad : Finset V} {F : ES V} {T : List V}
    (hT : Plain (W \ (U ∪ bad)) F T) : T.toFinset ∩ U = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨ht,hu⟩ := mem_inter.mp hv
  exact (mem_sdiff.mp (hT.inside v (List.mem_toFinset.mp ht))).2 (mem_union_left _ hu)

private lemma laid_base {W U bad : Finset V} {F : ES V} {T : List V} {L : ℕ} (hL : 0 < L)
    (hT : Plain (W \ (U ∪ bad)) F T) (ht : L ≤ T.length) (d : ℕ) : Laid W F U bad L d T := by
  have hn : T ≠ [] := List.length_pos_iff.mp (by omega)
  exact ⟨⟨hT.nodup,hT.chain, fun v hv => (mem_sdiff.mp (hT.inside v hv)).1⟩,hn,
    hT.inside _ (List.head_mem hn), hT.inside _ (List.getLast_mem hn),
    1, by decide, by simpa using ht, by simp [base_inter hT]⟩

private lemma avoid_count {W : Finset V} {F : ES V} (hF : On W F) (U bad Z : Finset V) (L : ℕ)
    (short : ∀ T, Plain ((W \ (U ∪ bad)) \ Z) F T → T.length ≤ L) :
    (F.filter fun e => Disjoint e.toFinset Z).card ≤ W.card * (L + U.card + bad.card) := by
  let X := (W \ (U ∪ bad)) \ Z
  let F' := inner X F
  have hF' : On X F' := fun e he => ⟨(hF e (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
  have few := no_long hF' L (fun Q hq => short Q ⟨hq.nodup,
    hq.chain.imp (fun _ _ ha => (mem_filter.mp ha).1),hq.inside⟩)
  have few' : F'.card ≤ W.card * L := few.trans (Nat.mul_le_mul_right _
    (card_le_card (sdiff_subset.trans sdiff_subset : X ⊆ W)))
  have hs : F.filter (fun e => Disjoint e.toFinset Z) ⊆ F' ∪ touch (U ∪ bad) F := by
    intro e he
    obtain ⟨he,hz⟩ := mem_filter.mp he
    by_cases hd : Disjoint e.toFinset (U ∪ bad)
    · exact mem_union_left _ (mem_filter.mpr ⟨he, fun v hv => mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨(hF e he).2 hv, Finset.disjoint_left.mp hd hv⟩,Finset.disjoint_left.mp hz hv⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he,hd⟩)
  have hb := touch_bound (U ∪ bad) F W.card (fun v _ => (inc_card hF v).le.trans (card_filter_le ..))
  have hu := Nat.mul_le_mul_right W.card (card_union_le U bad)
  calc
    _ ≤ _ := (card_le_card hs).trans (card_union_le ..)
    _ ≤ _ := Nat.add_le_add few' (hb.trans hu)
    _ = _ := by ring

/-- With enough routing capacity, choose a single cycle (or no edges) such that few base
edges avoid its vertices. Only the edges touching `U` consume connector capacity. -/
theorem one_round [Fintype V] {W U bad : Finset V} {E P : ES V} {L c d K B : ℕ}
    (hon : On W E) (hUW : U ⊆ W) (route : Joins W E U d K) (hl : 2 ≤ L) (hc : W.card ≤ c*L)
    (hbad : ∀ v ∈ W, v ∉ bad → (nb W (touch U P) v).card ≤ B)
    (hcap : bad.card + c*d + 2*B < K) :
    ∃ A ⊆ E \ P, Pack A 1 ∧ (touch U A).card ≤ 2*c*d ∧
      ((E \ P).filter fun e => Disjoint e.toFinset (verts A)).card ≤ W.card*(L+U.card+bad.card) := by
  classical
  let F := E \ P
  let G := W \ (U ∪ bad)
  have hF : On W F := On.subset hon sdiff_subset
  by_cases ex : ∃ Q, Laid W F U bad L d Q
  · obtain ⟨Q,hQ,maxQ⟩ := max_list ex (fun _ h => h.toPlain.length_le)
    obtain ⟨k,hk,hkl,hkd⟩ := hQ.budget
    have hkc : k ≤ c := Nat.le_of_mul_le_mul_right (hkl.trans (hQ.toPlain.length_le.trans hc)) (by omega)
    have hlen : L ≤ Q.length := (show L ≤ k*L by simpa using Nat.mul_le_mul_right L (show 1 ≤ k by omega)).trans hkl
    let Z := Q.toFinset ∩ U
    have hzb : Z.card ≤ c*d := by have := Nat.mul_le_mul_right d hkc; dsimp [Z]; omega
    have get (y : V) (hy : y ∈ G) := route P bad Z B hbad (by omega)
      (Q.getLast hQ.ne) hQ.finish y hy
    have short (T : List V) (hT : Plain (G \ Q.toFinset) F T) : T.length ≤ L := by
      by_contra! htl
      have hTG : Plain G F T := ⟨hT.nodup,hT.chain,fun v hv => (mem_sdiff.mp (hT.inside v hv)).1⟩
      have t := laid_base (by omega : 0 < L) hTG htl.le d
      obtain ⟨I,hiN,_,hid,hvs,hchain⟩ := get _ t.start
      let R := Q ++ I ++ T
      have hn' : R ≠ [] := by simp [R,hQ.ne]
      have hn : R.Nodup := by
        refine List.nodup_append.mpr ⟨nodup_join hQ.nodup hiN hvs,hT.nodup,?_⟩
        rintro v hv w hw rfl
        rcases List.mem_append.mp hv with hq | hi
        · exact (mem_sdiff.mp (hT.inside _ hw)).2 (List.mem_toFinset.mpr hq)
        · exact (mem_sdiff.mp (hTG.inside _ hw)).2 (mem_union_left _ (hvs _ hi).1)
      have hb : (R.toFinset ∩ U).card ≤ Z.card + d := by
        simp only [R,List.toFinset_append,union_inter_distrib_right,base_inter hTG,union_empty]
        simpa only [List.toFinset_append,union_inter_distrib_right,Z] using
          (hub_count_append Q I U).trans (Nat.add_le_add_left hid _)
      have laid : Laid W F U bad L d R := by
        refine ⟨⟨hn, join_lists hQ.ne t.ne hQ.chain hT.chain hchain, ?_⟩,hn',?_,?_,
          k+1,by omega,?_,?_⟩
        · intro v hv
          rcases List.mem_append.mp hv with hh | ht
          · rcases List.mem_append.mp hh with h | h
            · exact hQ.inside _ h
            · exact hUW (hvs _ h).1
          · exact t.inside _ ht
        · simpa only [R,List.append_assoc,List.head_append_of_ne_nil hQ.ne] using hQ.start
        · simpa only [R,List.getLast_append_of_ne_nil hn' t.ne] using t.finish
        · simp only [R,List.length_append,Nat.succ_mul]; omega
        · change Z.card + d ≤ k*d at hkd
          rw [Nat.succ_mul]; omega
      have := maxQ R laid
      simp only [R,List.length_append] at this
      omega
    obtain ⟨I,hiN,hIn,hId,hvs,hchain⟩ := get _ hQ.start
    let A := cyclicEdges (Q ++ I)
    have hA : A ⊆ F := close_list hQ.ne hQ.chain hchain
    have hi : 0 < I.length := List.length_pos_iff.mpr hIn
    have cyc : Cyc A := cyc_cyclicEdges (nodup_join hQ.nodup hiN hvs) (by simp; omega)
    have hve : verts A = (Q ++ I).toFinset := verts_cyclic
    have hU : (verts A ∩ U).card ≤ c*d := by
      rw [hve]
      exact (hub_count_append ..).trans ((Nat.add_le_add_left hId _).trans
        (hkd.trans (Nat.mul_le_mul_right d hkc)))
    refine ⟨A,hA,pack_one (.inl cyc),(touch_cycle_bound (On.subset hF hA) cyc U).trans ?_,
      avoid_count hF U bad (verts A) L ?_⟩
    · simpa only [Nat.mul_comm _ 2,Nat.mul_assoc] using Nat.mul_le_mul_right 2 hU
    · intro T hT
      apply short T ⟨hT.nodup,hT.chain,?_⟩
      intro v hv
      obtain ⟨hg,hn⟩ := mem_sdiff.mp (hT.inside _ hv)
      exact mem_sdiff.mpr ⟨hg,fun h => hn (hve ▸ List.mem_toFinset.mpr
        (List.mem_append_left I (List.mem_toFinset.mp h)))⟩
  · refine ⟨∅,empty_subset _,Pack.mono pack_empty (by decide),by simp [touch],avoid_count hF U bad _ L ?_⟩
    intro T hT
    by_contra! ht
    exact ex ⟨T,laid_base (by omega) ⟨hT.nodup,hT.chain,fun v hv => (mem_sdiff.mp (hT.inside _ hv)).1⟩ ht.le d⟩

end EG.Bulk
