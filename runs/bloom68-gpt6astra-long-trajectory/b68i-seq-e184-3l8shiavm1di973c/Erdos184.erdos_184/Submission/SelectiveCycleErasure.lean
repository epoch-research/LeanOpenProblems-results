import Submission.SelectiveForestSupport

/-!
# Elementary cycle partitions and selective marked-edge erasure

The existence theorem is deliberately unbounded: it deletes a nonempty simple
cycle from a positive even graph and inducts on the number of physical edges.
There is no linear-in-order hypothesis.  From any such partition we execute
exactly its cycles meeting the marked set.  Every unselected edge stays in the
remainder, and the number of executed cycles is at most the number of marks.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open SimpleGraph PhysicalGraph
open scoped Classical

namespace SelectiveScaffold

variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

/-- An even finite graph admits a finite exact partition into actual connected
2-regular subgraphs.  No size estimate, target induction or oracle is assumed. -/
theorem exists_elementary_cycle_partition (G : SimpleGraph V) (he : EvenGraph G) :
    ∃ D : Finset G.Subgraph, (∀ C ∈ D, IsCycle C.coe) ∧ IsDecomposition G D := by
  suffices ∀ n (G : SimpleGraph V), G.edgeFinset.card = n → EvenGraph G →
      ∃ D : Finset G.Subgraph, (∀ C ∈ D, IsCycle C.coe) ∧ IsDecomposition G D from
    this G.edgeFinset.card G rfl he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hn he
    by_cases hbot : G = ⊥
    · refine ⟨∅, by simp, ?_⟩
      constructor
      · intro C hC; simp at hC
      · simp [hbot]
    have hcy : ¬ G.IsAcyclic := fun hf => hbot (even_forest_eq_bot hf he)
    obtain ⟨v, p, hp⟩ : ∃ v, ∃ p : G.Walk v v, p.IsCycle := by
      simpa only [SimpleGraph.IsAcyclic, not_forall, not_not] using hcy
    let C := p.toSubgraph
    let R := G \ C.spanningCoe
    have hCG : C.spanningCoe ≤ G := C.spanningCoe_le
    have hce : EvenGraph C.spanningCoe := evenGraph_cycle_spanningCoe hp
    have hre : EvenGraph R := (evenGraph_sdiff_iff hCG).mpr (fun x => by
      exact ⟨fun _ => hce x, fun _ => he x⟩)
    have hpos : 0 < C.spanningCoe.edgeFinset.card := by
      apply Finset.card_pos.mpr
      exact ⟨s(v, p.snd), mem_edgeFinset.mpr (p.toSubgraph_adj_snd hp.not_nil)⟩
    have hsmall : R.edgeFinset.card < n := by
      have hc := Finset.card_le_card (edgeFinset_mono hCG)
      have hR : R.edgeFinset.card = G.edgeFinset.card - C.spanningCoe.edgeFinset.card := by
        change (G \ C.spanningCoe).edgeFinset.card = _
        rw [edgeFinset_sdiff, Finset.card_sdiff_of_subset (edgeFinset_mono hCG)]
      omega
    obtain ⟨D, hD, hdec⟩ := ih R.edgeFinset.card hsmall R (by congr!) hre
    let hRG : R ≤ G := sdiff_le
    let E := liftFamily hRG D
    have hE := lift_decomposition hRG hdec
    have hdis : ∀ B ∈ E, Disjoint C.edgeSet B.edgeSet := by
      intro B hB
      obtain ⟨B', hB', rfl⟩ := (mem_liftFamily hRG D B).mp hB
      apply Set.disjoint_left.mpr
      intro e heC heB
      have heR := B'.edgeSet_subset heB
      change e ∈ (G \ C.spanningCoe).edgeSet at heR
      rw [edgeSet_sdiff] at heR
      exact heR.2 heC
    refine ⟨insert C E, ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact walk_isCycle_toSubgraph hp
      · obtain ⟨B', hB', rfl⟩ := (mem_liftFamily hRG D B).mp hB
        exact hD B' hB'
    · constructor
      · intro B hB B' hB' hne
        rcases Finset.mem_insert.mp hB with rfl | hB <;>
          rcases Finset.mem_insert.mp hB' with rfl | hB'
        · exact (hne rfl).elim
        · exact hdis B' hB'
        · exact (hdis B hB).symm
        · exact hE.1 hB hB' hne
      · have hcover : C.edgeSet ∪ R.edgeSet = G.edgeSet := by
          ext e
          have hs := C.edgeSet_subset
          change (e ∈ C.edgeSet ∪ (G \ C.spanningCoe).edgeSet) ↔ e ∈ G.edgeSet
          rw [edgeSet_sdiff]
          change (e ∈ C.edgeSet ∨ e ∈ G.edgeSet ∧ e ∉ C.edgeSet) ↔ e ∈ G.edgeSet
          constructor
          · rintro (h | ⟨h, _⟩)
            · exact hs h
            · exact h
          · intro h
            by_cases he : e ∈ C.edgeSet
            · exact Or.inl he
            · exact Or.inr ⟨h, he⟩
        rw [← hcover, ← hE.2]
        ext e
        simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
        aesop

/-- The spanning graph consisting of precisely the edges of a finite family.
The vertices are still all original labels. -/
def familyGraph (D : Finset G.Subgraph) : SimpleGraph V where
  Adj x y := ∃ C ∈ D, C.Adj x y
  symm := ⟨by rintro x y ⟨C, hC, h⟩; exact ⟨C, hC, h.symm⟩⟩
  loopless := ⟨by rintro x ⟨C, _, h⟩; exact (C.adj_sub h).ne rfl⟩

@[simp] theorem familyGraph_edgeSet (D : Finset G.Subgraph) :
    (familyGraph D).edgeSet = ⋃ C ∈ D, C.edgeSet := by
  ext e
  induction e using Sym2.ind with | _ x y =>
    simp only [mem_edgeSet, familyGraph, Set.mem_iUnion, Subgraph.mem_edgeSet]
    constructor <;> rintro ⟨C, hC, he⟩ <;> exact ⟨C, hC, he⟩

theorem familyGraph_le (D : Finset G.Subgraph) : familyGraph D ≤ G := by
  rintro x y ⟨C, _, h⟩
  exact C.adj_sub h

@[simp] theorem familyGraph_empty : familyGraph (∅ : Finset G.Subgraph) = ⊥ := by
  ext x y
  simp [familyGraph]

@[simp] theorem familyGraph_insert (C : G.Subgraph) (D : Finset G.Subgraph) :
    familyGraph (insert C D) = C.spanningCoe ⊔ familyGraph D := by
  ext x y
  simp only [familyGraph, Finset.mem_insert, sup_adj, Subgraph.spanningCoe_adj]
  aesop

theorem familyGraph_eq_of_decomposition {D : Finset G.Subgraph} (hD : IsDecomposition G D) :
    familyGraph D = G := by
  apply edgeSet_injective
  exact (familyGraph_edgeSet D).trans hD.2

/-- Parity of a disjoint physical union is the sum of the two degree parities. -/
theorem evenGraph_sup_of_disjoint (hd : Disjoint G H) (hg : EvenGraph G) (hh : EvenGraph H) :
    EvenGraph (G ⊔ H) := by
  intro v
  have hdis : Disjoint (G.neighborFinset v) (H.neighborFinset v) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    exact Set.disjoint_left.mp (disjoint_edgeSet.mpr hd)
      (G.mem_edgeSet.mpr ((mem_neighborFinset G v w).mp hw)) (H.mem_edgeSet.mpr ((mem_neighborFinset H v w).mp hw'))
  have heq : (G ⊔ H).degree v = G.degree v + H.degree v := by
    change ((G ⊔ H).neighborFinset v).card = _
    rw [neighborFinset_sup, Finset.card_union_of_disjoint hdis]
    rfl
  have heven : Even (G.degree v + H.degree v) := (hg v).add (hh v)
  convert heq ▸ heven using 1
  congr!

/-- A subfamily of edge-disjoint cycles is itself even, even if the cycles
share physical vertices. -/
theorem familyGraph_even {D : Finset G.Subgraph}
    (hc : ∀ C ∈ D, IsCycle C.coe)
    (hd : Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet) :
    EvenGraph (familyGraph D) := by
  induction D using Finset.induction_on with
  | empty => intro v; simp [familyGraph_empty]
  | @insert C D hnot ih =>
    rw [familyGraph_insert]
    apply evenGraph_sup_of_disjoint
    · apply disjoint_edgeSet.mp
      rw [familyGraph_edgeSet]
      apply Set.disjoint_left.mpr
      intro e heC heD
      obtain ⟨B, hB, heB⟩ := Set.mem_iUnion₂.mp heD
      exact Set.disjoint_left.mp (hd (by simp) (by simp [hB])
        (fun h : C = B => hnot (h.symm ▸ hB))) heC heB
    · exact evenGraph_spanningCoe C (evenGraph_of_isCycle (hc C (by simp)))
    · exact ih (fun B hB => hc B (by simp [hB]))
        (fun B hB B' hB' hne => hd (by simp [hB]) (by simp [hB']) hne)

/-- Select *exactly* the original partition pieces that meet the marked set. -/
noncomputable def selected (D : Finset G.Subgraph) (M : Finset (Sym2 V)) : Finset G.Subgraph :=
  D.filter fun C => (C.edgeSet ∩ (M : Set (Sym2 V))).Nonempty

@[simp] theorem mem_selected (D : Finset G.Subgraph) (M : Finset (Sym2 V)) (C : G.Subgraph) :
    C ∈ selected D M ↔ C ∈ D ∧ ∃ e ∈ M, e ∈ C.edgeSet := by
  simp only [selected, Finset.mem_filter, Set.Nonempty, Set.mem_inter_iff, Finset.mem_coe]
  aesop

theorem selected_subset (D : Finset G.Subgraph) (M : Finset (Sym2 V)) : selected D M ⊆ D :=
  Finset.filter_subset _ _

/-- Injection into actual marked edges, not into pairs of cut crossings. -/
theorem selected_card_le {D : Finset G.Subgraph}
    (hd : Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet) (M : Finset (Sym2 V)) :
    (selected D M).card ≤ M.card := by
  have hhit : ∀ C : selected D M, ∃ e : M, e.val ∈ C.val.edgeSet := by
    intro C
    obtain ⟨_, e, he, hC⟩ := (mem_selected D M C.val).mp C.property
    exact ⟨⟨e, he⟩, hC⟩
  choose f hf using hhit
  have hinj : Function.Injective f := by
    intro C B h
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (hd (selected_subset D M C.property)
      (selected_subset D M B.property) hne) (hf C) (by simpa only [h] using hf B)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

/-- The only executed edge union. -/
noncomputable def markedGraph (D : Finset G.Subgraph) (M : Finset (Sym2 V)) : SimpleGraph V :=
  familyGraph (selected D M)

/-- All unselected edges remain, with all original labels and isolates. -/
noncomputable def eraseMarked (D : Finset G.Subgraph) (M : Finset (Sym2 V)) : SimpleGraph V :=
  G \ markedGraph D M

theorem markedGraph_even {D : Finset G.Subgraph} (hc : ∀ C ∈ D, IsCycle C.coe)
    (hd : IsDecomposition G D) (M : Finset (Sym2 V)) : EvenGraph (markedGraph D M) :=
  familyGraph_even (fun C hC => hc C (selected_subset D M hC))
    (fun _C hC _B hB hne => hd.1 (selected_subset D M hC) (selected_subset D M hB) hne)

theorem eraseMarked_even (he : EvenGraph G) {D : Finset G.Subgraph}
    (hc : ∀ C ∈ D, IsCycle C.coe) (hd : IsDecomposition G D) (M : Finset (Sym2 V)) :
    EvenGraph (eraseMarked D M) := by
  apply (evenGraph_sdiff_iff (familyGraph_le (selected D M))).mpr
  exact fun v => ⟨fun _ => markedGraph_even hc hd M v, fun _ => he v⟩

/-- Every marked physical edge is consumed. -/
theorem marked_subset {D : Finset G.Subgraph} (hd : IsDecomposition G D)
    {M : Finset (Sym2 V)} (hm : (M : Set (Sym2 V)) ⊆ G.edgeSet) :
    (M : Set (Sym2 V)) ⊆ (markedGraph D M).edgeSet := by
  intro e he
  have heG := hm he
  rw [← hd.2] at heG
  obtain ⟨C, hC, heC⟩ := Set.mem_iUnion₂.mp heG
  rw [markedGraph, familyGraph_edgeSet]
  exact Set.mem_iUnion₂.mpr ⟨C, (mem_selected D M C).mpr ⟨hC, e, he, heC⟩, heC⟩

/-- No part of an unselected cycle is deleted for free. -/
theorem unselected_edges_remain {D : Finset G.Subgraph} (hd : IsDecomposition G D)
    (M : Finset (Sym2 V)) {C : G.Subgraph} (hC : C ∈ D) (hn : C ∉ selected D M) :
    C.edgeSet ⊆ (eraseMarked D M).edgeSet := by
  intro e heC
  rw [eraseMarked, edgeSet_sdiff]
  refine ⟨C.edgeSet_subset heC, ?_⟩
  rw [markedGraph, familyGraph_edgeSet]
  rintro he
  obtain ⟨B, hB, heB⟩ := Set.mem_iUnion₂.mp he
  have hne : C ≠ B := fun h => hn (h.symm ▸ hB)
  exact Set.disjoint_left.mp (hd.1 hC (selected_subset D M hB) hne) heC heB

/-- Unconditional selective erasure.  `D` is an elementary partition, and the
executed family is its fixed filter `selected D M`. -/
theorem selective_cycle_erasure (G : SimpleGraph V) (he : EvenGraph G)
    (M : Finset (Sym2 V)) (hm : (M : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∃ D : Finset G.Subgraph,
      (∀ C ∈ D, IsCycle C.coe) ∧ IsDecomposition G D ∧
      (selected D M).card ≤ M.card ∧ EvenGraph (eraseMarked D M) ∧
      (M : Set (Sym2 V)) ⊆ (markedGraph D M).edgeSet ∧
      (∀ C ∈ D, C ∉ selected D M → C.edgeSet ⊆ (eraseMarked D M).edgeSet) := by
  obtain ⟨D, hc, hd⟩ := exists_elementary_cycle_partition G he
  exact ⟨D, hc, hd, selected_card_le hd.1 M, eraseMarked_even he hc hd M,
    marked_subset hd hm, fun _ hC hn => unselected_edges_remain hd M hC hn⟩

end SelectiveScaffold
