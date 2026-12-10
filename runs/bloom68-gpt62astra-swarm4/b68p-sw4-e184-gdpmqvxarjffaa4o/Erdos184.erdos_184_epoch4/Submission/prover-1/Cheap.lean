import Submission.Retirement

/-! # Elementary bounds for cycle-and-edge decompositions

With more than `t * |V|` edges (`2 ≤ t`), there is a cycle longer than `t`.
Peeling such cycles costs at most `|V|` pieces per dyadic density range;
at density at most two, use one piece per remaining edge.
-/

open SimpleGraph

namespace EGApprox
open Erdos184

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
/-- A family covering exactly the specified edges with allowed pieces. -/
private def Packs (S : Finset (Sym2 V)) (D : Finset G.Subgraph) : Prop :=
  (∀ H ∈ D, Good H.coe) ∧
  Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet ∧
  (⋃ H ∈ D, H.edgeSet) = S

open scoped Classical in
private lemma walk_piece {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    Good p.toSubgraph.coe := by
  refine Or.inl ⟨p.toSubgraph_connected, ?_⟩
  intro w
  rw [Subgraph.coe_degree, Subgraph.degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.prop)

open scoped Classical in
private lemma edge_piece {v w : V} (h : G.Adj v w) : Good (G.subgraphOfAdj h).coe := by
  refine Or.inr ?_
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hi : Function.Injective (Sym2.map ((↑) : (G.subgraphOfAdj h).verts → V)) :=
    Sym2.map.injective Subtype.val_injective
  rw [← Set.ncard_image_of_injective _ hi, Subgraph.image_coe_edgeSet_coe, G.edgeSet_subgraphOfAdj]
  simp

open scoped Classical in
private lemma exists_edge_piece {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    ∃ H : G.Subgraph, Good H.coe ∧ H.edgeSet = {e} := by
  induction e using Sym2.inductionOn with
  | _ v w =>
    have hw : G.Adj v w := mem_edgeFinset.mp he
    exact ⟨_, edge_piece hw, G.edgeSet_subgraphOfAdj hw⟩

private lemma Packs.empty : Packs (G := G) ∅ ∅ := by
  classical
  simp [Packs]

open scoped Classical in
private lemma Packs.insert_sdiff {S : Finset (Sym2 V)} {D : Finset G.Subgraph} (H : G.Subgraph)
    (hs : H.edgeSet ⊆ S) (hp : Good H.coe)
    (hD : Packs (S \ H.edgeSet.toFinset) D) : Packs S (insert H D) := by
  obtain ⟨hpD, hd, hu⟩ := hD
  have hsu (K : G.Subgraph) (hK : K ∈ D) : K.edgeSet ⊆ (↑S : Set (Sym2 V)) \ H.edgeSet := by
    have hsub : K.edgeSet ⊆ ⋃ T ∈ D, T.edgeSet :=
      Set.subset_iUnion₂_of_subset K hK (Set.Subset.refl _)
    rw [hu] at hsub
    simpa using hsub
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_insert.mp hK with rfl | h
    · exact hp
    · exact hpD K h
  · rw [Finset.coe_insert]
    exact hd.insert (fun K hK _ ↦ Set.disjoint_left.mpr (fun a ha hk ↦ (hsu K hK hk).2 ha))
  · rw [Finset.set_biUnion_insert, hu]
    simp only [Finset.coe_sdiff, Set.coe_toFinset]
    exact Set.union_sdiff_cancel hs

open scoped Classical in
/-- Greedy induction with a natural-valued accounting potential. -/
private lemma pack_of_decrease (cost : Finset (Sym2 V) → ℕ)
    (step : ∀ S ⊆ G.edgeFinset, S.Nonempty → ∃ H : G.Subgraph,
      H.edgeSet ⊆ S ∧ Good H.coe ∧ cost (S \ H.edgeSet.toFinset) < cost S) :
    ∀ S ⊆ G.edgeFinset, ∃ D : Finset G.Subgraph, Packs S D ∧ D.card ≤ cost S := by
  intro S
  induction h : cost S using Nat.strong_induction_on generalizing S with
  | h n ih =>
    intro hsub
    by_cases h0 : S.Nonempty
    · obtain ⟨H, hs, hp, hc⟩ := step _ hsub h0
      obtain ⟨D, hD, hk⟩ := ih _ (h ▸ hc) _ rfl (Finset.sdiff_subset.trans hsub)
      exact ⟨insert H D, Packs.insert_sdiff H hs hp hD,
        (Finset.card_insert_le H D).trans (by omega)⟩
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp h0
      exact ⟨_, Packs.empty, by simp⟩

open scoped Classical in
private lemma pack_single_edges (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) :
    ∃ D : Finset G.Subgraph, Packs S D ∧ D.card ≤ S.card := by
  apply pack_of_decrease (G := G) (·.card) _ S hS
  intro T hsub ⟨e, he⟩
  obtain ⟨H, hp, heq⟩ := exists_edge_piece (hsub he)
  refine ⟨H, ?_, hp, ?_⟩
  · simpa [heq] using he
  · simp [heq, Finset.sdiff_singleton_eq_erase, Finset.card_erase_lt_of_mem he]

open scoped Classical in
private lemma exists_low_degree_of_circumference_bound [Nonempty V] {t : ℕ} (ht : 2 ≤ t)
    (h : ∀ v (p : G.Walk v v), p.IsCycle → p.length ≤ t) : ∃ v, G.degree v ≤ t := by
  obtain ⟨u, v, p, hp, hm⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨u, ?_⟩
  have hsub : G.neighborFinset u ⊆ (Finset.range t).image p.getVert := by
    intro w hw
    have ha := (G.mem_neighborFinset u w).mp hw
    have hs : w ∈ p.support := by
      by_contra hn
      have hn' := hm w v (p.cons ha.symm) ((Walk.cons_isPath_iff _ _).mpr ⟨hp, hn⟩)
      simp at hn'
    have hi : p.support.idxOf w < t := by
      by_contra! hbig
      let q := p.takeUntil w hs
      have hq : q.length = p.support.idxOf w := p.length_takeUntil _
      have hc : (q.cons ha.symm).IsCycle := by
        rw [Walk.isCycle_iff_isPath_tail_and_le_length]
        exact ⟨by simpa using hp.takeUntil hs, by simp only [Walk.length_cons]; omega⟩
      have ht' := h w _ hc
      simp only [Walk.length_cons, hq] at ht'
      omega
    exact Finset.mem_image.mpr
      ⟨p.support.idxOf w, Finset.mem_range.mpr hi, p.getVert_support_idxOf hs⟩
  simpa using (Finset.card_le_card hsub).trans Finset.card_image_le

open scoped Classical in
private lemma density_of_circumference_bound {t : ℕ} (ht : 2 ≤ t)
    (h : ∀ v (p : G.Walk v v), p.IsCycle → p.length ≤ t) :
    G.edgeFinset.card ≤ t * Fintype.card V := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    cases isEmpty_or_nonempty V with
    | inl hV =>
      have he := G.card_edgeFinset_le_card_choose_two
      have hz : n = 0 := by rw [← hn, Fintype.card_eq_zero]
      subst n
      simpa using he
    | inr hV =>
      have hn' : 0 < n := hn ▸ Fintype.card_pos
      obtain ⟨u, hdeg⟩ := exists_low_degree_of_circumference_bound ht h
      let V' := ({u}ᶜ : Set V)
      have hcard : Fintype.card V' = n-1 := by
        rw [Fintype.card_compl_set, hn, @Fintype.card_unique ({u} : Set V)]
      let f : G.induce V' ↪g G := Embedding.induce V'
      have hc : ∀ w (q : (G.induce V').Walk w w), q.IsCycle → q.length ≤ t := by
        intro w q hq
        simpa using h (f w) (q.map f.toHom) (hq.map f.injective)
      have hi := ih _ (show n-1 < n by omega) hc hcard
      erw [show (G.induce V').edgeFinset.card = G.edgeFinset.card - G.degree u by
        exact (G.card_edgeFinset_induce_compl_singleton u).trans
          (G.card_edgeFinset_deleteIncidenceSet u)] at hi
      have hn'' : n = n-1+1 := by omega
      rw [hn'', Nat.mul_add, Nat.mul_one]
      omega

open scoped Classical in
private lemma long_piece_of_density (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset)
    {t : ℕ} (ht : 2 ≤ t) (hm : t * Fintype.card V < S.card) :
    ∃ H : G.Subgraph, H.edgeSet ⊆ S ∧ Good H.coe ∧ t < H.edgeSet.toFinset.card := by
  let G' : SimpleGraph V := fromEdgeSet S
  have hs' : (↑S : Set (Sym2 V)) ⊆ G.edgeSet := fun _ h ↦ mem_edgeFinset.mp (hS h)
  have hs : G'.edgeSet = (↑S : Set (Sym2 V)) := by
    rw [edgeSet_eq_iff]
    exact ⟨rfl, Set.disjoint_left.mpr (fun _ ha ↦ G.edgeSet_subset_compl_diagSet (hs' ha))⟩
  have hle : G' ≤ G := edgeSet_subset_edgeSet.mp <| hs ▸ hs'
  have hc : ∃ (v : V) (p : G'.Walk v v), p.IsCycle ∧ t < p.length := by
    by_contra! h
    have hfalse := density_of_circumference_bound ht h
    simp only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard, hs,
      Set.ncard_coe_finset] at hfalse
    exact hm.not_ge hfalse
  obtain ⟨v, p, hp, hl⟩ := hc
  let q := p.mapLe hle
  have hEq : q.toSubgraph.edgeSet = p.toSubgraph.edgeSet := by simp [q]
  refine ⟨q.toSubgraph, hEq ▸ hs ▸ p.toSubgraph.edgeSet_subset,
    walk_piece (hp.mapLe hle), ?_⟩
  have hedges : q.toSubgraph.edgeSet.toFinset = p.edges.toFinset := by
    ext e
    simp only [Set.mem_toFinset, hEq, Walk.mem_edges_toSubgraph, List.mem_toFinset]
  rwa [hedges, List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]

open scoped Classical in
/-- Extend a packing for at most `m` edges to a packing for at most `m + j * t` edges,
using at most `j` extra pieces whenever we can pull pieces of size at least `t`. -/
private lemma pack_sweep {m t b : ℕ}
    (base : ∀ S ⊆ G.edgeFinset, S.card ≤ m → ∃ D : Finset G.Subgraph, Packs S D ∧ D.card ≤ b)
    (step : ∀ S ⊆ G.edgeFinset, m < S.card → ∃ H : G.Subgraph,
      H.edgeSet ⊆ S ∧ Good H.coe ∧ t ≤ H.edgeSet.toFinset.card)
    (j : ℕ) : ∀ S ⊆ G.edgeFinset, S.card ≤ m + j*t → ∃ D : Finset G.Subgraph,
      Packs S D ∧ D.card ≤ b+j := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro S hS hc
    by_cases hsmall : S.card ≤ m
    · obtain ⟨D, hd, hcard⟩ := base _ hS hsmall
      exact ⟨D, hd, by omega⟩
    obtain ⟨H, hH, hp, hsz⟩ := step _ hS (by omega)
    have hf : H.edgeSet.toFinset ⊆ S := by simpa using hH
    have hc' : (S \ H.edgeSet.toFinset).card ≤ m+j*t := by
      rw [Finset.card_sdiff_of_subset hf]
      rw [Nat.succ_mul] at hc
      omega
    obtain ⟨D, hd, hcard⟩ := ih _ (Finset.sdiff_subset.trans hS) hc'
    exact ⟨insert H D, Packs.insert_sdiff _ hH hp hd,
      (Finset.card_insert_le _ _).trans (by omega)⟩

open scoped Classical in
private lemma pack_dyadic (k : ℕ) : ∀ S ⊆ G.edgeFinset, S.card ≤ 2^(k+1) * Fintype.card V →
    ∃ D : Finset G.Subgraph, Packs S D ∧ D.card ≤ (k+2)*Fintype.card V := by
  induction k with
  | zero =>
    intro S hS hc
    obtain ⟨D, hD, hc'⟩ := pack_single_edges _ hS
    exact ⟨D, hD, hc'.trans hc⟩
  | succ k ih =>
    have hstep : ∀ S ⊆ G.edgeFinset, 2^(k+1) * Fintype.card V < S.card → ∃ H : G.Subgraph,
        H.edgeSet ⊆ S ∧ Good H.coe ∧ 2^(k+1) ≤ H.edgeSet.toFinset.card := by
      intro S hS hc
      have ht : 2 ≤ 2^(k+1) := by simp only [pow_succ]; have := Nat.two_pow_pos k; omega
      obtain ⟨H, hH, hp, hsz⟩ := long_piece_of_density _ hS ht hc
      exact ⟨H, hH, hp, hsz.le⟩
    intro S hS hc
    obtain ⟨D, hd, hb⟩ := pack_sweep ih hstep (Fintype.card V) S hS (by
      convert hc using 1
      ring)
    exact ⟨D, hd, hb.trans_eq (by ring)⟩

end EGApprox

namespace Erdos184
variable {V : Type*} [Fintype V]

open scoped Classical in
/-- Paying for each edge separately always gives a decomposition. -/
theorem costLE_single_edges' (G : SimpleGraph V) : CostLE G G.edgeFinset.card := by
  classical
  obtain ⟨D, hd, hb⟩ := EGApprox.pack_single_edges _ (Finset.Subset.refl G.edgeFinset)
  exact ⟨D, hd.1, ⟨hd.2.1, by simpa using hd.2.2⟩, hb⟩

/-- A graph on `n` vertices has a decomposition into at most `(⌈log₂ n⌉ + 2) * n` pieces. -/
theorem costLE_logarithmic (G : SimpleGraph V) :
    CostLE G ((Nat.clog 2 (Fintype.card V) + 2) * Fintype.card V) := by
  classical
  let n := Fintype.card V
  have hc := G.card_edgeFinset_le_card_choose_two
  have hc' : n.choose 2 ≤ n*n := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have hlog : n ≤ 2^(Nat.clog 2 n+1) :=
    (Nat.le_pow_clog (show 1 < 2 by decide) n).trans (by rw [pow_succ]; omega)
  obtain ⟨D, hd, hb⟩ := EGApprox.pack_dyadic (Nat.clog 2 n) _ (Finset.Subset.refl G.edgeFinset)
    ((hc.trans hc').trans (Nat.mul_le_mul_right _ hlog))
  exact ⟨D, hd.1, ⟨hd.2.1, by simpa using hd.2.2⟩, hb⟩

end Erdos184

namespace EGApprox
open Erdos184

variable {V : Type*} [Fintype V]

/-- Isolated vertices outside `S` do not enter the logarithmic bound. -/
theorem costLE_logarithmic_of_support (H : SimpleGraph V) (S : Finset V)
    (hs : H.support ⊆ (S : Set V)) : CostLE H ((Nat.clog 2 S.card + 2) * S.card) := by
  apply CostLE.of_induce (s := (S : Set V)) _ hs
  simpa only [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset] using
    costLE_logarithmic (H.induce (S : Set V))

open scoped Classical in
/-- Add the costs of pairwise disjoint finite edge blocks to pay for their union. -/
theorem costLE_edgeFinsetUnion [DecidableEq V] {ι : Type*} (I : Finset ι) (E : ι → Finset (Sym2 V))
    (k : ι → ℕ) (hd : (I : Set ι).PairwiseDisjoint E)
    (hc : ∀ i ∈ I, CostLE (fromEdgeSet (E i : Set (Sym2 V))) (k i)) :
    CostLE (fromEdgeSet (I.biUnion E : Set (Sym2 V))) (∑ i ∈ I, k i) := by
  induction I using Finset.induction_on with
  | empty => simpa using (CostLE.bot (V := V))
  | @insert i I hi ih =>
    have hdI : (I : Set ι).PairwiseDisjoint E :=
      fun _ h₁ _ h₂ ↦ hd (Finset.mem_insert_of_mem h₁) (Finset.mem_insert_of_mem h₂)
    have hdi : Disjoint (E i) (I.biUnion E) := (Finset.disjoint_biUnion_right ..).mpr fun j hj ↦
      hd (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (by rintro rfl; exact hi hj)
    rw [Finset.biUnion_insert, Finset.coe_union, fromEdgeSet_union, Finset.sum_insert hi]
    apply (hc i (Finset.mem_insert_self ..)).sup
      (ih hdI (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj)))
    rw [← disjoint_edgeSet, edgeSet_fromEdgeSet, edgeSet_fromEdgeSet]
    exact (Finset.disjoint_coe.mpr hdi).mono Set.sdiff_subset Set.sdiff_subset

open scoped Classical in
/-- Realize a prescribed cycle edge block as an ambient partial graph of cost one. -/
theorem partial_of_cycle_edges_eq [DecidableEq V] {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    {E : Finset (Sym2 V)} (hc : c.IsCycle) (he : c.edges.toFinset = E) :
    ∃ P : SimpleGraph V, P ≤ G ∧ P.edgeFinset = E ∧ CostLE P 1 := by
  let P := c.toSubgraph.spanningCoe
  let H : P.Subgraph := { c.toSubgraph with adj_sub := fun h ↦ h }
  refine ⟨P, c.toSubgraph.spanningCoe_le, ?_, {H}, ?_, ?_, by simp⟩
  · rw [← he]
    ext e
    simp only [P, mem_edgeFinset, Subgraph.edgeSet_spanningCoe, Walk.mem_edges_toSubgraph,
      List.mem_toFinset]
  · intro J hJ
    obtain rfl := Finset.mem_singleton.mp hJ
    exact walk_piece hc
  · exact ⟨by simp, by simpa using (show H.edgeSet = P.edgeSet from rfl)⟩

end EGApprox
