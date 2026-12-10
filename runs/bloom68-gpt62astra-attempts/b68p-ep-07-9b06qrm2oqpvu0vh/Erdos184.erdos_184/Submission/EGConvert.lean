import Submission.EGBase

/-! # Realizing an edge-pack certificate as a subgraph decomposition -/

namespace EG

open SimpleGraph

variable {V : Type*}

/-- Zipping with the rotation by one joins each index to its successor modulo the length. -/
private theorem ring_ofFn_range [DecidableEq V] {n : ℕ} (f : Fin (n + 3) → V) :
    (ring (List.ofFn f) : Set (Sym2 V)) = Set.range (fun i ↦ s(f i, f (i + 1))) := by
  ext e
  simp only [Finset.mem_coe, ring, List.mem_toFinset, List.mem_iff_getElem, List.length_map,
    List.length_zip, List.length_rotate, List.length_ofFn, min_self, List.getElem_map,
    List.getElem_zip, List.getElem_rotate, List.getElem_ofFn, Set.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.val, j.isLt, rfl⟩

private theorem cycleGraph_edge_range (n : ℕ) :
    (cycleGraph (n + 3)).edgeSet = Set.range (fun i : Fin (n + 3) ↦ s(i, i + 1)) := by
  ext e
  induction e using Sym2.ind with | h i j =>
    rw [mem_edgeSet, cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
    constructor
    · rintro (rfl | rfl)
      · exact ⟨j, Sym2.eq_swap⟩
      · exact ⟨i, rfl⟩
    · rintro ⟨t, ht⟩
      rcases Sym2.eq_iff.mp ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl rfl

variable [Fintype V]

open scoped Classical in
/-- The listed vertices give a (not necessarily induced) copy of the cycle graph in `G`.
Its subgraph edge set, in the original vertex type, is exactly `ring l`. -/
theorem exists_cycle_of_ring_subset [DecidableEq V] (G : SimpleGraph V) (l : List V) (hn : l.Nodup)
    (hl : 3 ≤ l.length) (hsub : ring l ⊆ G.edgeFinset) :
    ∃ H : G.Subgraph, H.edgeSet = (ring l : Set (Sym2 V)) ∧
      H.coe.Connected ∧ H.coe.IsRegularOfDegree 2 := by
  induction l using List.ofFnRec with | _ m f =>
    rw [List.length_ofFn] at hl
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hl
    have hedges : (ring (List.ofFn f) : Set (Sym2 V)) =
        Sym2.map f '' (cycleGraph (n + 3)).edgeSet := by
      rw [ring_ofFn_range, cycleGraph_edge_range, ← Set.range_comp']
      rfl
    let c : (cycleGraph (n + 3)).Copy G :=
      ⟨⟨f, fun {i j} hij ↦ by
        apply (G.mem_edgeSet).mp
        apply mem_edgeFinset.mp
        apply hsub
        change s(f i, f j) ∈ (ring (List.ofFn f) : Set (Sym2 V))
        rw [hedges]
        exact ⟨s(i, j), hij, rfl⟩⟩, List.nodup_ofFn.mp hn⟩
    refine ⟨c.toSubgraph, ?_, c.isoToSubgraph.connected_iff.mp cycleGraph_connected, ?_⟩
    · rw [Copy.toSubgraph, Subgraph.edgeSet_map, Subgraph.edgeSet_top, hedges]
      rfl
    · intro v
      obtain ⟨i, rfl⟩ := c.isoToSubgraph.surjective v
      exact (c.isoToSubgraph.degree_eq i).trans cycleGraph_degree_three_le

open scoped Classical in
/-- A single ambient edge, viewed both in `Sym2 V` and in the vertex subtype of its piece. -/
private theorem exists_single (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ H : G.Subgraph, H.edgeSet = {e} ∧ H.coe.edgeFinset.card = 1 := by
  induction e using Sym2.ind with | h x y =>
    let H := G.subgraphOfAdj (v := x) (w := y) he
    have hH : H.edgeSet = {s(x, y)} := G.edgeSet_subgraphOfAdj _
    refine ⟨H, hH, ?_⟩
    change H.coe.edgeSet.toFinset.card = 1
    rw [← Set.ncard_eq_toFinset_card']
    calc
      _ = (Sym2.map (Subtype.val : H.verts → V) '' H.coe.edgeSet).ncard :=
        (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
      _ = 1 := by rw [H.image_coe_edgeSet_coe, hH, Set.ncard_singleton]

open scoped Classical in
/-- A partial decomposition: the pieces live in `G`, but cover exactly `E`. -/
private def Realized (G : SimpleGraph V) (E : Finset (Sym2 V)) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph,
    (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
    Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet ∧
    (⋃ H ∈ (D : Set G.Subgraph), H.edgeSet) = (E : Set (Sym2 V)) ∧ D.card ≤ k

open scoped Classical in
private theorem realized_piece {G : SimpleGraph V} {E : Finset (Sym2 V)} (H : G.Subgraph)
    (he : H.edgeSet = (E : Set (Sym2 V)))
    (h : (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) :
    Realized G E 1 :=
  ⟨{H}, by simpa using h, by simp, by simpa using he, by simp⟩

variable [DecidableEq V]

private theorem realized_union {G : SimpleGraph V} {E F : Finset (Sym2 V)} {a b : ℕ}
    (hE : Realized G E a) (hF : Realized G F b) (hd : Disjoint E F) :
    Realized G (E ∪ F) (a + b) := by
  classical
  obtain ⟨X, goodX, disX, coversX, sizeX⟩ := hE
  obtain ⟨Y, goodY, disY, coversY, sizeY⟩ := hF
  refine ⟨X ∪ Y, ?_, ?_, ?_, (Finset.card_union_le _ _).trans (Nat.add_le_add sizeX sizeY)⟩
  · intro H hH
    exact (Finset.mem_union.mp hH).elim (goodX H) (goodY H)
  · rw [Finset.coe_union]
    apply disX.union disY
    intro H hH J hJ _
    have d := Finset.disjoint_coe.mpr hd
    rw [← coversX, ← coversY] at d
    exact d.mono (Set.subset_biUnion_of_mem hH) (Set.subset_biUnion_of_mem hJ)
  · simp only [Finset.coe_union, Set.biUnion_union, coversX, coversY]

open scoped Classical in
private theorem Pack.realized (G : SimpleGraph V) {E : Finset (Sym2 V)} {k : ℕ}
    (p : Pack E k) : E ⊆ G.edgeFinset → Realized G E k := by
  induction p with
  | empty => exact fun _ ↦ ⟨∅, by simp⟩
  | one e =>
    intro hsub
    have he := mem_edgeFinset.mp (hsub (Finset.mem_singleton_self e))
    obtain ⟨H, hH, hcard⟩ := exists_single G he
    exact realized_piece H (by simpa only [Finset.coe_singleton] using hH) (Or.inr hcard)
  | cycle l hn hl =>
    intro hsub
    obtain ⟨H, hH, hcycle⟩ := exists_cycle_of_ring_subset G l hn hl hsub
    exact realized_piece H hH (Or.inl hcycle)
  | join p q hd ihp ihq =>
    intro hsub
    exact realized_union (ihp (Finset.subset_union_left.trans hsub))
      (ihq (Finset.subset_union_right.trans hsub)) hd
  | mono p hab ih =>
    intro hsub
    obtain ⟨D, good, dis, covers, bound⟩ := ih hsub
    exact ⟨D, good, dis, covers, bound.trans hab⟩

open scoped Classical in
/-- A certificate covering all edges of `G` yields an edge decomposition of `G` with at
most the certified number of pieces, each a connected 2-regular graph or a single edge.

For a goal using the named predicate from `Submission.Spec`, `unfold IsCycleOrEdge` followed
by `convert! EG.Pack.toDecomposition G p` reconciles the `Fintype` instances on neighbor sets. -/
theorem Pack.toDecomposition (G : SimpleGraph V) {k : ℕ} (p : Pack G.edgeFinset k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ k := by
  obtain ⟨D, good, dis, covers, bound⟩ := p.realized G (Finset.Subset.refl _)
  exact ⟨D, good, ⟨dis, covers.trans G.coe_edgeFinset⟩, bound⟩

end EG
