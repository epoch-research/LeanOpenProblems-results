import Submission.EGCore

/-!
# From edge partitions to subgraph decompositions

A cyclic vertex list embeds a cycle graph in the ambient graph. Taking the image
subgraph (rather than the induced subgraph) keeps exactly the listed edges, even
if the ambient graph has chords.

If the cycle-or-edge condition is packaged as a predicate on arbitrary graphs,
unfold that predicate and use `convert! admits_to_subgraphs G ha`: this accounts
for the specialized `Fintype` instance for neighbors of a subgraph.
-/

namespace Erdos184.EG

open SimpleGraph

variable {V : Type*}

/-- The last edge, from the last entry back to the first, is included by modular
addition on the indices. -/
private theorem cycleEdges_eq_range (L : List V) [NeZero L.length] :
    (cycleEdges L : Set (Sym2 V)) =
      Set.range (fun i : Fin L.length => s(L.get i, L.get (i + 1))) := by
  classical
  have ht : (L ++ L.take 1).tail = L.rotate 1 := by cases L <;> simp
  have hz : (L ++ L.take 1).zip (L.rotate 1) = L.zip (L.rotate 1) := by
    simpa using List.zip_append (l₁ := L) (r₁ := L.take 1) (l₂ := L.rotate 1) (r₂ := []) (by simp)
  let f (i : Fin L.length) := s(L.get i, L.get (i + 1))
  have he : cycleEdges L = (List.ofFn f).toFinset := by
    rw [cycleEdges, walkEdges, ht, hz, List.map_zip_eq_zipWith]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [f, Function.curry, Fin.add_def, Nat.add_mod_mod]
  ext e
  rw [he, Finset.mem_coe, List.mem_toFinset]
  exact List.mem_ofFn' f e

private theorem cycleGraph_edgeSet_eq_range {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (cycleGraph n).edgeSet = Set.range (fun i : Fin n => s(i, i + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  ext e
  induction e using Sym2.ind with
  | h i j =>
    rw [mem_edgeSet, cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
    constructor
    · rintro (rfl | rfl)
      · exact ⟨j, Sym2.eq_swap⟩
      · exact ⟨i, rfl⟩
    · rintro ⟨x, hx⟩
      rcases Sym2.eq_iff.mp hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

open scoped Classical in
private theorem cycleGraph_shape {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Connected ∧ (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨cycleGraph_connected, fun _ => cycleGraph_degree_three_le⟩

open scoped Classical in
private theorem realize_list_cycle [Fintype V] (G : SimpleGraph V) (L : List V)
    (hnd : L.Nodup) (hlen : 3 ≤ L.length) (hsub : cycleEdges L ⊆ G.edgeFinset) :
    ∃ H : G.Subgraph, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      H.edgeSet = (cycleEdges L : Set (Sym2 V)) := by
  classical
  have : NeZero L.length := ⟨by omega⟩
  have he : Sym2.map L.get '' (cycleGraph L.length).edgeSet = (cycleEdges L : Set (Sym2 V)) := by
    rw [cycleGraph_edgeSet_eq_range hlen, cycleEdges_eq_range, ← Set.range_comp']
    rfl
  let φ : cycleGraph L.length →g G := {
    toFun := L.get
    map_rel' := by
      intro i j hij
      apply G.mem_edgeSet.mp
      apply mem_edgeFinset.mp
      apply hsub
      change Sym2.map L.get s(i, j) ∈ (cycleEdges L : Set (Sym2 V))
      rw [← he]
      exact ⟨s(i, j), hij, rfl⟩ }
  let C := φ.toCopy hnd.injective_get
  obtain ⟨hc, hr⟩ := cycleGraph_shape hlen
  refine ⟨C.toSubgraph, ⟨C.isoToSubgraph.connected_iff.mp hc, ?_⟩, ?_⟩
  · intro v
    obtain ⟨u, rfl⟩ := C.isoToSubgraph.surjective v
    exact (C.isoToSubgraph.degree_eq u).trans (hr u)
  · change (Subgraph.map φ ⊤).edgeSet = _
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_top]
    exact he

open scoped Classical in
/-- Realize a single piece as a subgraph with its *exact* ambient edge set. -/
theorem isPiece_to_subgraph [Fintype V] (G : SimpleGraph V) {A : Edges V}
    (hp : IsPiece A) (hsub : A ⊆ G.edgeFinset) :
    ∃ H : G.Subgraph,
      ((H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      H.edgeSet = (A : Set (Sym2 V)) := by
  classical
  rcases hp with h | ⟨L, hnd, hlen, rfl⟩
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h
    induction e using Sym2.ind with
    | h u v =>
      have hadj : G.Adj u v := mem_edgeFinset.mp (hsub (Finset.mem_singleton_self _))
      let H := G.subgraphOfAdj hadj
      have he : H.edgeSet = {s(u, v)} := edgeSet_subgraphOfAdj hadj
      refine ⟨H, Or.inr ?_, by simpa using he⟩
      calc
        H.coe.edgeFinset.card = H.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
        _ = (Sym2.map (fun x : H.verts => (x : V)) '' H.coe.edgeSet).ncard :=
          (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
        _ = 1 := by rw [H.image_coe_edgeSet_coe, he, Set.ncard_singleton]
  · obtain ⟨H, hC, he⟩ := realize_list_cycle G L hnd hlen hsub
    exact ⟨H, Or.inl hC, he⟩

open scoped Classical in
/-- An edge partition into at most `k` pieces realizes a decomposition of the graph
into at most `k` cycle or single-edge subgraphs. -/
theorem admits_to_subgraphs [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (ha : Admits G.edgeFinset k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ k := by
  classical
  obtain ⟨P, hp, ⟨hd, hu⟩, hc⟩ := ha
  have hsub {A : Edges V} (hA : A ∈ P) : A ⊆ G.edgeFinset := by
    rw [← hu]
    exact Finset.subset_biUnion_of_mem id hA
  choose H hgood hedge using fun a : P =>
    isPiece_to_subgraph G (hp a.val a.property) (hsub a.property)
  refine ⟨P.attach.image H, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro J hJ
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hJ
    exact hgood a
  · intro J hJ K hK hne
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hK
    have hab : a.val ≠ b.val := fun h => hne (congrArg H (Subtype.ext h))
    change Disjoint (H a).edgeSet (H b).edgeSet
    simp only [hedge]
    exact Finset.disjoint_coe.mpr (hd a.property b.property hab)
  · apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun J => Set.iUnion_subset fun _ => J.edgeSet_subset
    · intro e he
      have hmem : e ∈ G.edgeFinset := mem_edgeFinset.mpr he
      rw [← hu] at hmem
      obtain ⟨a, ha, hea⟩ := Finset.mem_biUnion.mp hmem
      let i : P := ⟨a, ha⟩
      refine Set.mem_iUnion₂.mpr ⟨H i, Finset.mem_image_of_mem H (P.mem_attach i), ?_⟩
      rw [hedge]
      exact hea
  · calc
      (P.attach.image H).card ≤ P.attach.card := Finset.card_image_le
      _ = P.card := Finset.card_attach
      _ ≤ k := hc

end Erdos184.EG
