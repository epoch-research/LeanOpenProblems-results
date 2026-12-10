import Submission.Piece

/-!
# Transporting local edge packs

An injective graph homomorphism preserves cycles and edge disjointness. In particular, a
pack in the graph induced on `S` can be used in the original graph. If all neighbors of
`A ⊆ S` belong to `S`, restriction also preserves degrees and incident edges at `A`.
-/

namespace EG184

open SimpleGraph

universe u v

open scoped Classical in
/-- The semidense packing hypothesis, uniform over finite vertex types in universe `u`. -/
def SemiLocal (c n₀ : ℕ) : Prop :=
  ∀ {W : Type u} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (A : Finset W),
    n₀ ≤ Fintype.card W → Fintype.card W ≤ 12 * A.card →
    (∀ w ∈ A, (Fintype.card W) ^ 9999 ≤ (J.degree w) ^ 10000) →
    ∃ B ⊆ A, A.card ≤ 2 * B.card ∧ ∃ L : List (Piece J), IsPack L ∧
      (∀ u ∈ B, ∀ v, J.Adj u v → s(u, v) ∈ covered L) ∧ L.length ≤ c * Fintype.card W

section Transport

variable {W : Type v} {V : Type u} {J : SimpleGraph W} {G : SimpleGraph V}

/-- Transport an edge or cycle along an injective graph homomorphism. -/
def Piece.map (f : J →g G) (hf : Function.Injective f) : Piece J → Piece G
  | .single h => .single (f.map_adj h)
  | .cycle w hw => .cycle (w.map f) (hw.map hf)

@[simp] theorem Piece.edges_map (f : J →g G) (hf : Function.Injective f) (p : Piece J) :
    (p.map f hf).edges = p.edges.map (⟨f, hf⟩ : W ↪ V).sym2Map := by
  classical
  cases p with
  | single h => simp [Piece.map]
  | cycle w hw => ext e; simp [Piece.map]

/-- Map the pieces in a list, in the same order, along an injective graph homomorphism. -/
def mapPack (f : J →g G) (hf : Function.Injective f) (L : List (Piece J)) : List (Piece G) :=
  L.map (Piece.map f hf)

@[simp] theorem length_mapPack (f : J →g G) (hf : Function.Injective f) (L : List (Piece J)) :
    (mapPack f hf L).length = L.length := List.length_map _

@[simp] theorem isPack_mapPack (f : J →g G) (hf : Function.Injective f) (L : List (Piece J)) :
    IsPack (mapPack f hf L) ↔ IsPack L := by
  simp only [IsPack, mapPack, List.pairwise_map, Piece.edges_map, Finset.disjoint_map]

@[simp] theorem covered_mapPack (f : J →g G) (hf : Function.Injective f) (L : List (Piece J)) :
    covered (mapPack f hf L) = (covered L).map (⟨f, hf⟩ : W ↪ V).sym2Map := by
  classical
  induction L with
  | nil => simp [mapPack]
  | cons p L ih =>
    change covered (p.map f hf :: mapPack f hf L) = _
    rw [covered_cons, covered_cons, ih, Piece.edges_map, Finset.map_union]

theorem mem_covered_mapPack (f : J →g G) (hf : Function.Injective f) (L : List (Piece J))
    (e : Sym2 W) : Sym2.map f e ∈ covered (mapPack f hf L) ↔ e ∈ covered L := by
  rw [covered_mapPack]
  exact Finset.mem_map' (⟨f, hf⟩ : W ↪ V).sym2Map

/-- For a spanning subgraph, transport leaves the covered edge finset unchanged. -/
@[simp] theorem covered_mapPack_ofLE {H : SimpleGraph V} (h : H ≤ G) (L : List (Piece H)) :
    covered (mapPack (Hom.ofLE h) Function.injective_id L) = covered L := by
  ext e
  have hm := mem_covered_mapPack (Hom.ofLE h) Function.injective_id L e
  change Sym2.map id e ∈ _ ↔ _ at hm
  rwa [Sym2.map_id] at hm

end Transport

open scoped Classical in
/-- Apply `SemiLocal` on `S` and map its witnesses back to `G`. The neighbor condition is
needed only at `A`, not at all vertices of `S`. -/
theorem localPull {c n₀ : ℕ} (hlocal : SemiLocal.{u} c n₀)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S A : Finset V)
    (hAS : A ⊆ S) (hN : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ S)
    (hmin : n₀ ≤ S.card) (hsize : S.card ≤ 12 * A.card)
    (hdeg : ∀ w ∈ A, S.card ^ 9999 ≤ (G.degree w) ^ 10000) :
    ∃ B ⊆ A, A.card ≤ 2 * B.card ∧ ∃ L : List (Piece G), IsPack L ∧
      (∀ u ∈ B, ∀ v, G.Adj u v → s(u, v) ∈ covered L) ∧ L.length ≤ c * S.card := by
  classical
  let J : SimpleGraph ↥S := G.induce (S : Set V)
  let A' : Finset ↥S := A.subtype (· ∈ S)
  have hcard : A'.card = A.card := by
    dsimp only [A']
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr (fun _ hx => hAS hx)]
  obtain ⟨B, hB, hhalf, L, hpack, hcov, hlen⟩ := hlocal J A'
    (by rwa [Fintype.card_coe]) (by rwa [Fintype.card_coe, hcard]) (by
      intro w hw
      have hwA : w.val ∈ A := Finset.mem_subtype.mp hw
      have hn : G.neighborSet w.val ⊆ (S : Set V) := fun v hv => hN w hwA v hv
      rw [Fintype.card_coe]
      apply (hdeg w hwA).trans_eq
      apply congrArg (· ^ 10000)
      -- `↥S` and `↥(S : Set V)` may carry different enumeration instances.
      convert! (degree_induce_of_neighborSet_subset (v := w) hn).symm using 1
      congr 1
      exact Subsingleton.elim _ _)
  let f : J →g G := (Embedding.induce (S : Set V)).toHom
  have hf : Function.Injective f := Subtype.val_injective
  refine ⟨B.map (Function.Embedding.subtype (· ∈ S)), ?_, ?_, mapPack f hf L,
    (isPack_mapPack f hf L).2 hpack, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_subtype.mp (hB hw)
  · simpa only [Finset.card_map, hcard] using hhalf
  · intro x hx y hxy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
    let z : ↥S := ⟨y, hN w (Finset.mem_subtype.mp (hB hw)) y hxy⟩
    exact (mem_covered_mapPack f hf L s(w, z)).2 (hcov w hw z hxy)
  · simpa only [length_mapPack, Fintype.card_coe] using hlen

/-- Pack a prescribed finite set of edges using one singleton per edge. -/
private theorem singlesOfFiniteEdges {V : Type u} (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∃ L : List (Piece G), IsPack L ∧ (∀ p ∈ L, ∃ (x y : V) (h : G.Adj x y), p = .single h) ∧
      covered L = E ∧ L.length = E.card := by
  classical
  induction E using Finset.induction with
  | empty => exact ⟨[], isPack_nil, by simp, covered_nil, by simp⟩
  | insert e E he ih =>
    obtain ⟨L, hp, hs, hc, hl⟩ := ih (fun _ hx => hE (Finset.mem_insert_of_mem hx))
    induction e using Sym2.inductionOn with
    | _ x y =>
      have h : G.Adj x y := G.mem_edgeSet.mp (hE (Finset.mem_insert_self _ _))
      refine ⟨.single h :: L, isPack_cons.mpr ⟨?_, hp⟩, ?_, ?_, ?_⟩
      · simpa only [Piece.edges_single, hc, Finset.disjoint_singleton_left] using he
      · intro p hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨x, y, h, rfl⟩
        · exact hs p hmem
      · rw [covered_cons, Piece.edges_single, hc, Finset.singleton_union]
      · rw [List.length_cons, hl, Finset.card_insert_of_notMem he]

open scoped Classical in
/-- The stronger form of the small-case construction: every piece is a single edge, and
coverage is exactly the set of edges with both endpoints in `S`. -/
theorem singletonPackInside {V : Type u} (G : SimpleGraph V) (S : Finset V) :
    ∃ L : List (Piece G), IsPack L ∧ (∀ p ∈ L, ∃ (x y : V) (h : G.Adj x y), p = .single h) ∧
      covered L = S.sym2.filter (· ∈ G.edgeSet) ∧ L.length ≤ S.card ^ 2 := by
  classical
  let E := S.sym2.filter (· ∈ G.edgeSet)
  obtain ⟨L, hp, hs, hc, hl⟩ := singlesOfFiniteEdges G E (fun _ he => (Finset.mem_filter.mp he).2)
  refine ⟨L, hp, hs, hc, hl.le.trans ?_⟩
  calc E.card ≤ S.sym2.card := Finset.card_filter_le _ _
    _ ≤ (S ×ˢ S).card := by rw [Finset.sym2_eq_image]; exact Finset.card_image_le
    _ = S.card ^ 2 := by rw [Finset.card_product, pow_two]

/-- A quadratic fallback with no size or degree hypotheses. In fact `B = A` works. -/
theorem smallLocal {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S A : Finset V)
    (hAS : A ⊆ S) (hN : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ S) :
    ∃ B ⊆ A, A.card ≤ 2 * B.card ∧ ∃ L : List (Piece G), IsPack L ∧
      (∀ u ∈ B, ∀ v, G.Adj u v → s(u, v) ∈ covered L) ∧ L.length ≤ S.card ^ 2 := by
  classical
  obtain ⟨L, hp, _, hc, hl⟩ := singletonPackInside G S
  refine ⟨A, Finset.Subset.rfl, by omega, L, hp, ?_, hl⟩
  intro u hu v huv
  rw [hc]
  exact Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hAS hu, hN u hu v huv⟩,
    G.mem_edgeSet.mpr huv⟩

end EG184
