import Submission.CostBasic

/-!
# Closing the paths of a complement decomposition through a reservoir

`EG184.cost_core_assemble` books one singleton for each leftover edge of the
complement, and one cycle for each complement path closed by a reservoir route.
The unbooked edges are a bipartite graph and a graph on the reservoir subtype.
The path decomposition, routes, and bipartite cost bound are explicit inputs.
-/

namespace EG184
open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- A simple path of length at least two, with all internal vertices in `R`,
uses no edge with both ends outside `R`. In particular, even the direct edge
between its two prescribed endpoints cannot occur. -/
private theorem route_no_outside_edge {R : Finset V} {x y u v : V} {q : G.Walk x y}
    (hp : q.IsPath) (hl : 2 ≤ q.length)
    (hin : ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ R) (hu : u ∉ R) (hv : v ∉ R) :
    s(u, v) ∉ q.edgeSet := by
  intro he
  have endpoint (z : V) (hs : z ∈ q.support) (hz : z ∉ R) : z = x ∨ z = y := by
    by_contra! hn
    exact hz (hin z hs hn.1 hn.2)
  have hne := (q.adj_of_mem_edges he).ne
  have hxy : s(x, y) ∈ q.edges := by
    rcases endpoint u (q.fst_mem_support_of_mem_edges he) hu with ux | uy <;>
      rcases endpoint v (q.snd_mem_support_of_mem_edges he) hv with vx | vy
    · exact (hne (ux.trans vx.symm)).elim
    · simpa only [ux, vy] using (Walk.mem_edgeSet.mp he)
    · simpa only [uy, vx, Sym2.eq_swap (a := y) (b := x)] using (Walk.mem_edgeSet.mp he)
    · exact (hne (uy.trans vy.symm)).elim
  have := hp.length_eq_one_of_mem_edges hxy
  omega

/-- Gluing the outside path to the reversed inside route gives the *entire*
cycle, not a cycle extracted from a proper subwalk. -/
private theorem close_outside_path {R : Finset V} {x y : V} {p q : G.Walk x y}
    (hp : p.IsPath) (hout : ∀ z ∈ p.support, z ∉ R) (hq : q.IsPath) (hl : 2 ≤ q.length)
    (hin : ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ R) : (p.append q.reverse).IsCycle := by
  have notHead {u v : V} {w : G.Walk u v} (hw : w.IsPath) : u ∉ w.support.tail := by
    have hn := hw.support_nodup
    rw [← w.cons_tail_support, List.nodup_cons] at hn
    exact hn.1
  apply hp.isCycle_append hq.reverse _ (Or.inr (by rw [Walk.length_reverse]; omega))
  apply List.disjoint_left.mpr
  intro z hzp hzq
  apply hout z (List.mem_of_mem_tail hzp)
  apply hin z (by simpa only [Walk.support_reverse, List.mem_reverse] using List.mem_of_mem_tail hzq)
  · rintro rfl; exact notHead hp hzp
  · rintro rfl; exact notHead hq.reverse hzq

variable [Fintype V]

/-- Book an indexed family of pairwise edge-disjoint pieces as a single
subgraph. Working on the union of their edge sets also handles empty families. -/
private theorem book_pieces {I : Type*} [Fintype I] (t : I → Finset (Sym2 V))
    (hp : ∀ i, Piece (t i))
    (hd : Pairwise fun i j => Disjoint (t i : Set (Sym2 V)) (t j : Set (Sym2 V)))
    (hle : ∀ i, (t i : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet = (⋃ i, (t i : Set (Sym2 V))) ∧
      cost H ≤ Fintype.card I := by
  let E : Set (Sym2 V) := ⋃ i, (t i : Set _)
  let H := fromEdgeSet E
  have hEG : E ⊆ G.edgeSet := Set.iUnion_subset hle
  have heq : H.edgeSet = E := by
    rw [show H = fromEdgeSet E from rfl, edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun _ he => G.edgeSet_subset_compl_diagSet (hEG he)).sdiff_eq_left
  let D := Finset.univ.image t
  have hD : Parts H D := by
    apply Parts.of_biUnion
    · intro s hs
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      exact hp i
    · intro s hs s' hs' hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs'
      exact Finset.disjoint_coe.mp (hd (ne_of_apply_ne t hne))
    · ext e
      rw [mem_edgeFinset, heq]
      simp [D, E]
  refine ⟨H, (fromEdgeSet_le G).mpr (Set.sdiff_subset.trans hEG), heq, (cost_le hD).trans ?_⟩
  exact Finset.card_image_le.trans_eq (Finset.card_univ (α := I))

/-- After booking all outside-outside edges, split off the remaining induced
reservoir graph. The difference admits the membership-in-`R` two-coloring. -/
private theorem cost_residual (P : SimpleGraph V) (R : Finset V)
    (hno : ∀ {u v}, u ∉ R → v ∉ R → ¬P.Adj u v)
    (hbip : ∀ H : SimpleGraph V, (∃ c : V → Bool, ∀ {u v}, H.Adj u v → c u ≠ c v) →
      cost H ≤ 2 * Fintype.card V) :
    cost P ≤ 2 * Fintype.card V + cost (P.induce (R : Set V)) := by
  let J := P \ (P.induce (R : Set V)).spanningCoe
  have hb : cost J ≤ 2 * Fintype.card V := by
    apply hbip J
    refine ⟨fun x => decide (x ∈ R), ?_⟩
    intro u v huv
    obtain ⟨h, hn⟩ := (sdiff_adj ..).mp huv
    by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
    · exact (hn ((spanningCoe_induce_adj P (R : Set V) u v).mpr ⟨h, hu, hv⟩)).elim
    · simp [hu, hv]
    · simp [hu, hv]
    · exact (hno hu hv h).elim
  have hs : cost P ≤ cost (P.induce (R : Set V)) + cost J := cost_le_induce_add_sdiff P
  omega

variable [DecidableEq V]

/-- A path decomposition of the induced complement of `R`, together with
edge-disjoint nontrivial reservoir routes between the matching endpoints,
reduces the cost of `G` to the cost of one graph on `R`. -/
theorem cost_core_assemble (G : SimpleGraph V) (R : Finset V)
    (hbip : ∀ H : SimpleGraph V, (∃ c : V → Bool, ∀ {u v}, H.Adj u v → c u ≠ c v) →
      cost H ≤ 2 * Fintype.card V)
    (r : ℕ) (a b : Fin r → (↑Rᶜ : Set V))
    (p : ∀ i, (G.induce (↑Rᶜ : Set V)).Walk (a i) (b i)) (F : Finset (Sym2 (↑Rᶜ : Set V)))
    (hp : ∀ i, (p i).IsPath ∧ a i ≠ b i) (hF : F ⊆ (G.induce (↑Rᶜ : Set V)).edgeFinset)
    (hFp : ∀ i, Disjoint (↑F : Set _) (p i).edgeSet)
    (hpp : (Set.univ : Set (Fin r)).PairwiseDisjoint (fun i => (p i).edgeSet))
    (hcover : ((↑F : Set _) ∪ ⋃ i, (p i).edgeSet) = (G.induce (↑Rᶜ : Set V)).edgeSet)
    (q : ∀ i, G.Walk (a i : V) (b i : V))
    (hq : ∀ i, (q i).IsPath ∧ 2 ≤ (q i).length ∧
      ∀ z ∈ (q i).support, z ≠ (a i : V) → z ≠ (b i : V) → z ∈ R)
    (hqq : (Set.univ : Set (Fin r)).PairwiseDisjoint (fun i => (q i).edgeSet)) :
    ∃ K : SimpleGraph (R : Set V), cost G ≤ F.card + r + 2 * Fintype.card V + cost K := by
  let A : Set V := ↑Rᶜ
  let f := (Embedding.induce (G := G) A).toHom
  let incl := Sym2.map (Subtype.val : A → V)
  have hi : Function.Injective incl := Sym2.map.injective Subtype.val_injective
  let P (i : Fin r) : G.Walk (a i : V) (b i : V) := (p i).map f
  let C (i : Fin r) := (P i).append (q i).reverse
  have hC (i : Fin r) : (C i).IsCycle := by
    apply close_outside_path ((hp i).1.map (f := f) Subtype.val_injective) _
      (hq i).1 (hq i).2.1 (hq i).2.2
    intro z hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp ((Walk.support_map f (p i)) ▸ hz)
    exact Finset.mem_compl.mp w.property
  have Cset (i : Fin r) : (C i).edgeSet = incl '' (p i).edgeSet ∪ (q i).edgeSet :=
    (Walk.edgeSet_append (P i) (q i).reverse).trans
      (congrArg₂ (· ∪ ·) (Walk.edgeSet_map f (p i)) (Walk.edgeSet_reverse (q i)))
  have fresh (i : Fin r) (T : Set (Sym2 A)) : Disjoint (incl '' T) (q i).edgeSet := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨e, _, rfl⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      exact route_no_outside_edge (hq i).1 (hq i).2.1 (hq i).2.2
        (Finset.mem_compl.mp u.property) (Finset.mem_compl.mp v.property)
  have disjC : Pairwise fun i j => Disjoint (C i).edgeSet (C j).edgeSet := by
    intro i j hij
    rw [Cset, Cset, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨Set.disjoint_image_of_injective hi (hpp (Set.mem_univ i) (Set.mem_univ j) hij), fresh j _⟩,
      ⟨(fresh i _).symm, hqq (Set.mem_univ i) (Set.mem_univ j) hij⟩⟩
  have disjF (i : Fin r) : Disjoint (incl '' (F : Set _)) (C i).edgeSet := by
    rw [Cset, Set.disjoint_union_right]
    exact ⟨Set.disjoint_image_of_injective hi (hFp i), fresh i _⟩
  -- The sum type counts each leftover singleton once and each closed path once.
  let t : ↥F ⊕ Fin r → Finset (Sym2 V) :=
    Sum.elim (fun e => {incl e.val}) (fun i => (C i).edges.toFinset)
  have hsingle (e : F) : (↑(t (.inl e)) : Set _) = {incl e.val} := Finset.coe_singleton _
  have hcycle (i : Fin r) : (↑(t (.inr i)) : Set _) = (C i).edgeSet := (C i).coe_edges_toFinset
  have hsub (e : F) : ({incl e.val} : Set _) ⊆ incl '' (F : Set _) :=
    Set.singleton_subset_iff.mpr ⟨e.val, e.property, rfl⟩
  obtain ⟨H, hHG, hHedges, hcost⟩ := book_pieces (G := G) t
    (by
      rintro (e | i)
      · exact Piece.singleton (incl e.val)
      · exact Piece.of_isCycle (hC i))
    (by
      intro i j hij
      cases i with
      | inl e => cases j with
        | inl e' =>
          rw [hsingle, hsingle, Set.disjoint_singleton]
          intro he; exact hij (congrArg Sum.inl (Subtype.ext (hi he)))
        | inr j => rw [hsingle, hcycle]; exact (disjF j).mono_left (hsub e)
      | inr i => cases j with
        | inl e => rw [hcycle, hsingle]; exact ((disjF i).mono_left (hsub e)).symm
        | inr j => rw [hcycle, hcycle]; exact disjC (ne_of_apply_ne Sum.inr hij))
    (by
      intro i
      cases i with
      | inl e =>
        rw [hsingle]
        exact Set.singleton_subset_iff.mpr (f.map_mem_edgeSet (mem_edgeFinset.mp (hF e.property)))
      | inr i => rw [hcycle]; exact (C i).edges_subset_edgeSet)
  have outside {u v : V} (hu : u ∉ R) (hv : v ∉ R) (h : G.Adj u v) : H.Adj u v := by
    let z : Sym2 A := s(⟨u, Finset.mem_compl.mpr hu⟩, ⟨v, Finset.mem_compl.mpr hv⟩)
    have hz : z ∈ (G.induce A).edgeSet := h
    rw [← hcover] at hz
    change incl z ∈ H.edgeSet
    rw [hHedges]
    rcases hz with he | he
    · refine Set.mem_iUnion.mpr ⟨.inl ⟨z, he⟩, ?_⟩
      rw [hsingle]; rfl
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
      refine Set.mem_iUnion.mpr ⟨.inr i, ?_⟩
      rw [hcycle, Cset]
      exact Or.inl ⟨z, hi, rfl⟩
  let rem := G \ H
  have hrem := cost_residual rem R (fun hu hv h => h.2 (outside hu hv h.1)) hbip
  have hbook : cost G ≤ cost H + cost rem := cost_le_add_cost_sdiff hHG
  have hcnt : cost H ≤ F.card + r := by
    simpa only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] using hcost
  exact ⟨rem.induce (R : Set V), by omega⟩

end EG184
