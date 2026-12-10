import Submission.Base

/-! Reduction to even degrees, with a forest of uncovered edges. -/

namespace EG.Bip
open SimpleGraph Finset
variable {V : Type*} [Fintype V]

open scoped Classical in
/-- An acyclic graph supported on `U` has at most `U.card` edges. -/
private theorem forest_bound (H : SimpleGraph V) (U : Finset V) (ha : H.IsAcyclic)
    (hs : H.support ⊆ (U : Set V)) : H.edgeFinset.card ≤ U.card := by
  classical
  rw [← card_edgeFinset_induce_of_support_subset hs]
  let K := H.induce (U : Set V)
  suffices hh : K.edgeFinset.card ≤ U.card by convert! hh
  rcases isEmpty_or_nonempty (↥U) with h | h
  · have : K.edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with | _ v w => exact isEmptyElim v
    simp [this]
  · obtain ⟨T, hKT, _, ht⟩ :=
      (connected_top (V := ↥U)).exists_isTree_le_of_le_of_isAcyclic
        (show K ≤ ⊤ from le_top) (ha.induce _)
    have hc := ht.card_edgeFinset
    rw [Fintype.card_coe] at hc
    exact (card_le_card (edgeFinset_mono hKT)).trans (by omega)

open scoped Classical in
/-- Closed trails have even degree in their spanning edge graph. -/
private theorem trail_even {H : SimpleGraph V} {v : V} (p : H.Walk v v) (hp : p.IsTrail)
    (w : V) : Even (p.toSubgraph.spanningCoe.degree w) := by
  classical
  let K := p.toSubgraph.spanningCoe
  have he : K.edgeFinset = p.edges.toFinset := by
    ext e
    simp [K, Subgraph.edgeSet_spanningCoe]
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, he, hp.edges_nodup.card_eq_countP]
  exact (hp.even_countP_edges_iff w).2 (by simp)

open scoped Classical in
/-- A maximum even subgraph leaves only a forest: otherwise a whole cycle can be added. -/
theorem even_core (G : SimpleGraph V) (U : Finset V)
    (hs : ∀ e ∈ G.edgeFinset, ∀ v ∈ e, v ∈ U) :
    ∃ H ≤ G, (∀ v, Even (H.degree v)) ∧ (G.edgeFinset \ H.edgeFinset).card ≤ U.card := by
  classical
  let S := (univ : Finset (SimpleGraph V)).filter (fun H => H ≤ G ∧ ∀ v, Even (H.degree v))
  have hb : (⊥ : SimpleGraph V) ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, bot_le, fun v => ?_⟩
    rw [SimpleGraph.degree, neighborFinset_bot, card_empty]
    exact ⟨0, rfl⟩
  obtain ⟨H, hH, hmax⟩ := S.exists_max_image (fun K => K.edgeFinset.card) ⟨⊥, hb⟩
  obtain ⟨hle, hev⟩ := (mem_filter.mp hH).2
  refine ⟨H, hle, hev, ?_⟩
  let F := G \ H
  have ha : F.IsAcyclic := by
    intro v p hp
    let C := p.toSubgraph.spanningCoe
    have hCF : C ≤ F := p.toSubgraph.spanningCoe_le
    have hd : Disjoint C H := disjoint_sdiff_self_left.mono_left hCF
    have hc : C.edgeFinset.Nonempty := by
      have he : p.edges ≠ [] := by simpa using hp.not_nil
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ he
      exact ⟨e, mem_edgeFinset.mpr (by simpa [C, Subgraph.edgeSet_spanningCoe] using he)⟩
    have hs' : C ⊔ H ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _, sup_le (hCF.trans sdiff_le) hle, fun w => ?_⟩
      have hdeg := congrArg Finset.card (neighborFinset_sup_of_disjoint w hd)
      rw [card_disjUnion] at hdeg
      have eqd : (C ⊔ H).degree w = C.degree w + H.degree w := by convert! hdeg
      convert! (show Even ((C ⊔ H).degree w) by
        rw [eqd]
        convert! (trail_even p hp.isTrail w).add (hev w))
    have h : (C ⊔ H).edgeFinset.card ≤ H.edgeFinset.card := by convert! hmax _ hs'
    rw [edgeFinset_sup, card_union_of_disjoint (disjoint_edgeFinset.mpr hd)] at h
    have := hc.card_pos
    omega
  have he : G.edgeFinset \ H.edgeFinset = F.edgeFinset := by
    ext e
    simp [F]
  rw [he]
  have hsF : F.support ⊆ (U : Set V) := by
    rintro x ⟨y, hxy⟩
    exact hs s(x, y) (mem_edgeFinset.mpr (show G.Adj x y from hxy.1)) x (by simp)
  convert! forest_bound F U ha hsF

omit [Fintype V] in
/-- Pay one atom per edge of the residual forest. -/
theorem singles (E : Finset (Sym2 V)) (h : ∀ e ∈ E, ¬e.IsDiag) : Pack E E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => exact .empty
  | @insert e s he ih =>
    rw [card_insert_of_notMem he, ← singleton_union]
    exact (Pack.union (.single (h e (mem_insert_self ..)))
      (ih (fun a ha => h a (mem_insert_of_mem ha))) (by simpa)).mono (by omega)

end EG.Bip
