import Submission.HN.ResearchDense4.CrossingCompact
import Mathlib.Topology.Separation.Profinite


namespace HN4.Crossing
open Set

variable {X : Type*} [TopologicalSpace X] [T2Space X]

private theorem split_td {K S T : Set X} (hk : IsCompact K) (hd : IsTotallyDisconnected K)
    (hs : IsClosed S) (ht : IsClosed T) (hst : Disjoint S T) :
    ∃ A B : Set X, IsClosed A ∧ IsClosed B ∧ A ∪ B = K ∧ Disjoint A B ∧
      Disjoint A T ∧ Disjoint B S := by
  apply closed_partition_of_not_crosses hk hs ht
  rintro ⟨C,-,hcon,hC,⟨x,hx,hxs⟩,y,hy,hyt⟩
  exact disjoint_left.mp hst ((hd _ hC hcon.isPreconnected hx hy) ▸ hxs) hyt


theorem totallyDisconnected_union_of_compact {K L : Set X} (hk : IsCompact K) (hl : IsCompact L)
    (hd : IsTotallyDisconnected K) (he : IsTotallyDisconnected L) : IsTotallyDisconnected (K ∪ L) := by
  intro C hC hc x hx y hy
  by_contra hn
  obtain ⟨A,B,hA,hB,hab,hdAB,hAy,hBx⟩ := split_td hk hd (isClosed_singleton (x := x))
    (isClosed_singleton (x := y)) (by simpa using hn)
  have hsep : Disjoint ({x} ∪ A) ({y} ∪ B) := by
    apply disjoint_left.mpr; rintro z (hz | hz) (hz' | hz')
    · exact hn ((mem_singleton_iff.mp hz).symm.trans (mem_singleton_iff.mp hz'))
    · exact disjoint_left.mp hBx hz' hz
    · exact disjoint_left.mp hAy hz hz'
    · exact disjoint_left.mp hdAB hz hz'
  obtain ⟨A',B',hA',hB',hab',hdAB',hAy',hBx'⟩ := split_td hl he
    (isClosed_singleton.union hA) (isClosed_singleton.union hB) hsep
  let P := A ∪ A'
  let Q := B ∪ B'
  have hPQ : Disjoint P Q := by
    apply disjoint_left.mpr; rintro z (hz | hz) (hz' | hz')
    · exact disjoint_left.mp hdAB hz hz'
    · exact disjoint_left.mp hBx' hz' (Or.inr hz)
    · exact disjoint_left.mp hAy' hz (Or.inr hz')
    · exact disjoint_left.mp hdAB' hz hz'
  have hcover : C ⊆ P ∪ Q := by
    intro z hz; have h := hC hz; rw [← hab, ← hab'] at h
    rcases h with (ha|hb)|(ha|hb)
    exacts [Or.inl (Or.inl ha), Or.inr (Or.inl hb), Or.inl (Or.inr ha), Or.inr (Or.inr hb)]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hc P Q (hA.union hA') (hB.union hB')
      hcover (by rw [disjoint_iff_inter_eq_empty.mp hPQ, inter_empty]) with h | h
  · rcases h hy with ha | ha'
    · exact disjoint_left.mp hAy ha rfl
    · exact disjoint_left.mp hAy' ha' (Or.inl rfl)
  · rcases h hx with hb | hb'
    · exact disjoint_left.mp hBx hb rfl
    · exact disjoint_left.mp hBx' hb' (Or.inl rfl)


theorem totallyDisconnected_finite_iUnion {ι : Type*} [Finite ι] (F : ι → Set X)
    (hk : ∀ i, IsCompact (F i)) (hd : ∀ i, IsTotallyDisconnected (F i)) :
    IsTotallyDisconnected (⋃ i, F i) := by
  classical
  let _ := Fintype.ofFinite ι
  have aux (I : Finset ι) : IsTotallyDisconnected (⋃ i ∈ I, F i) := by
    induction I using Finset.induction_on with
    | empty => simpa using (@isTotallyDisconnected_empty X _)
    | insert i s hi ih =>
      rw [Finset.set_biUnion_insert]
      exact totallyDisconnected_union_of_compact (hk _) (s.isCompact_biUnion fun i _ => hk i)
        (hd _) ih
  simpa using aux Finset.univ


theorem totallyDisconnected_compact_inter_iUnion {ι : Type*} [Finite ι] (F : ι → Set X)
    (hf : ∀ i, IsClosed (F i)) (hd : ∀ i, IsTotallyDisconnected (F i))
    {K : Set X} (hk : IsCompact K) : IsTotallyDisconnected (K ∩ ⋃ i, F i) := by
  rw [inter_iUnion]
  exact totallyDisconnected_finite_iUnion _ (fun i => hk.inter_right (hf i))
    (fun i t ht hcon => hd i t (ht.trans inter_subset_right) hcon)


theorem compact_clopen_partition_neighborhood [LocallyCompactSpace X] {H O : Set X} {x : X}
    (hH : IsClosed H) (hd : ∀ (K : Set X), IsCompact K → IsTotallyDisconnected (K ∩ H))
    (hO : IsOpen O) (hxO : x ∈ O) (hxH : x ∈ H) :
    ∃ A B : Set X, IsCompact A ∧ IsClosed B ∧ x ∈ A ∧ A ⊆ O ∧ Disjoint A B ∧ A ∪ B = H := by
  obtain ⟨K,hK,hxK,hKO⟩ := exists_compact_subset hO hxO
  let T := (interior K)ᶜ
  have hT : IsClosed T := isOpen_interior.isClosed_compl
  obtain ⟨A,B,hA,hB,hcov,hdis,hAT,hBx⟩ := split_td (hK.inter_right hH) (hd _ hK)
    (isClosed_singleton (x := x)) hT (by simpa [T] using hxK)
  have Hsub : A ∪ B ⊆ K ∩ H := hcov.subset
  have haK : A ⊆ K := (subset_union_left.trans Hsub).trans inter_subset_left
  refine ⟨A, B ∪ (H ∩ T), hK.of_isClosed_subset hA haK, hB.union (hH.inter hT), ?_,
    haK.trans hKO, ?_, ?_⟩
  · exact (hcov.superset ⟨interior_subset hxK, hxH⟩).resolve_right
      (fun hb => disjoint_left.mp hBx hb rfl)
  · apply disjoint_left.mpr
    rintro y hy (hy'|hy')
    · exact disjoint_left.mp hdis hy hy'
    · exact disjoint_left.mp hAT hy hy'.2
  · ext y
    constructor
    · rintro (ha|(hb|ht))
      · exact (Hsub (Or.inl ha)).2
      · exact (Hsub (Or.inr hb)).2
      · exact ht.1
    · intro hy
      by_cases hyK : y ∈ interior K
      · exact (hcov.superset ⟨interior_subset hyK,hy⟩).elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr ⟨hy,hyK⟩)


theorem totallyDisconnected_of_compact_inter [LocallyCompactSpace X] {H : Set X}
    (hH : IsClosed H) (hd : ∀ (K : Set X), IsCompact K → IsTotallyDisconnected (K ∩ H)) :
    IsTotallyDisconnected H := by
  intro C hC hc x hx y hy
  by_contra hxy
  obtain ⟨A,B,ha,hb,hxA,hyA,hAB,hcov⟩ := compact_clopen_partition_neighborhood hH hd
    (isClosed_singleton (x := y)).isOpen_compl hxy (hC hx)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hc A B ha.isClosed hb
      (hC.trans hcov.superset) (by rw [hAB.inter_eq, inter_empty]) with h | h
  · exact hyA (h hy) rfl
  · exact disjoint_left.mp hAB hxA (h hx)

end HN4.Crossing
