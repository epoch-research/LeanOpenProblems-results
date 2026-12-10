import Submission.Core
import Submission.PathsChains

/-! # A bounded-end path decomposition for any finite simple graph

`EGSolve.bounded_end_path_decomposition G` gives the existential statement;
`EGSolve.exists_boundedPathDecomposition G` packages it as a `Fin m`-indexed family
of nontrivial simple paths partitioning the edges of `G`, with at most `2 |V|`
paths and at most six path ends at any vertex. There is no bipartiteness,
connectivity, or even-degree hypothesis.
-/
namespace EGSolve
open SimpleGraph Finset Function PathConstruction
variable {V : Type*} [Fintype V]

/-- An edge partition for routing: nontrivial vertex-simple paths with bounded
number and bounded endpoint load. No disjointness of interiors is asserted. -/
structure BoundedPathDecomposition (G : SimpleGraph V) where
  m : ℕ
  size_le : m ≤ 2 * Fintype.card V
  a : Fin m → V
  b : Fin m → V
  p : (i : Fin m) → G.Walk (a i) (b i)
  ends_ne : ∀ i, a i ≠ b i
  isPath : ∀ i, (p i).IsPath
  disjoint : Pairwise fun i j => Disjoint (p i).toSubgraph.edgeSet (p j).toSubgraph.edgeSet
  cover : (⋃ i, (p i).toSubgraph.edgeSet) = G.edgeSet
  endpoint_card : ∀ v, Nat.card {i : Fin m // a i = v ∨ b i = v} ≤ 6

/-- Finset form of the endpoint bound. It uses the caller's decision procedure
rather than fixing a classical equality test on vertices. -/
theorem BoundedPathDecomposition.endpoint_le {G : SimpleGraph V} (D : BoundedPathDecomposition G)
    (v : V) [DecidablePred (fun i => D.a i = v ∨ D.b i = v)] :
    (univ.filter fun i => D.a i = v ∨ D.b i = v).card ≤ 6 := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact D.endpoint_card v

/-- Each physical edge has a unique owner in the path family. -/
theorem BoundedPathDecomposition.existsUnique_index {G : SimpleGraph V} (D : BoundedPathDecomposition G)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : ∃! i, e ∈ (D.p i).toSubgraph.edgeSet := by
  rw [← D.cover, Set.mem_iUnion] at he
  obtain ⟨i,hi⟩ := he
  refine ⟨i,hi,fun j hj => ?_⟩
  by_contra hji
  exact Set.disjoint_left.mp (D.disjoint hji) hj hi

open Classical in
omit [Fintype V] in
private lemma code_load {I C : Type*} [Fintype I] [Fintype C] (f : I → V × C) (hf : Injective f)
    (v : V) : (univ.filter fun i => (f i).1 = v).card ≤ Fintype.card C := by
  classical
  rw [← card_univ]
  apply card_le_card_of_injOn (fun i => (f i).2) (by simp)
  intro i hi j hj he
  exact hf (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he)

/-- Existence of a bounded-end path partition, including for an empty graph. -/
theorem exists_boundedPathDecomposition (G : SimpleGraph V) : Nonempty (BoundedPathDecomposition G) := by
  classical
  let r (v : V) := ((Fintype.equivFin V) v).val
  have hr : Injective r := Fin.val_injective.comp (Fintype.equivFin V).injective
  obtain ⟨T⟩ := exists_rows G r hr
  let Z := {e : G.edgeSet // T.IsEnd e}
  let m := Fintype.card Z
  let idx : Fin m ≃ Z := (Fintype.equivFin Z).symm
  let P (i : Fin m) : T.Prefix (idx i).val := Classical.choice (T.exists_prefix hr _)
  let S (i : Fin m) := T.startCode (P i).first
  let E (i : Fin m) := T.endCode (idx i).val
  have hs : Injective S := by
    intro i j hij
    have he : (P i).first = (P j).first := T.start_inj (P i).start (P j).start hij
    exact idx.injective <| Subtype.ext <| T.end_unique (idx i).prop (idx j).prop
      (P i).chain (he.symm ▸ (P j).chain)
  have ht : Injective E := fun i j hij => idx.injective <| Subtype.ext <|
    T.end_inj (idx i).prop (idx j).prop hij
  have hm := Fintype.card_le_of_injective S hs
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hm
  refine ⟨{
    m := m, size_le := by omega
    a := fun i => T.tail (P i).first
    b := fun i => T.tip (idx i).val
    p := fun i => (P i).walk
    ends_ne := fun i => (P i).distinct
    isPath := fun i => (P i).isPath
    disjoint := ?_, cover := ?_, endpoint_card := ?_ }⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro e hi hj
    let x : G.edgeSet := ⟨e, (P i).walk.toSubgraph.edgeSet_subset hi⟩
    rw [Walk.edgeSet_toSubgraph] at hi hj
    exact hij <| idx.injective <| Subtype.ext <| T.end_unique (idx i).prop (idx j).prop
      (((P i).edges x).mp hi) (((P j).edges x).mp hj)
  · apply Set.Subset.antisymm (Set.iUnion_subset fun i => (P i).walk.toSubgraph.edgeSet_subset)
    intro e he
    let x : G.edgeSet := ⟨e,he⟩
    obtain ⟨f,hf,hx⟩ := T.reaches_end (Fintype.card V) (fun v => ((Fintype.equivFin V) v).isLt.le) x
    obtain ⟨i,hi⟩ := idx.surjective (⟨f,hf⟩ : Z)
    apply Set.mem_iUnion.mpr ⟨i,?_⟩
    rw [Walk.edgeSet_toSubgraph]
    exact ((P i).edges x).mpr ((congrArg Subtype.val hi).symm ▸ hx)
  · intro v
    have ha := code_load S hs v
    have hb := code_load E ht v
    simp only [Fintype.card_prod, Fintype.card_bool] at ha hb
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, filter_or]
    exact (card_union_le ..).trans (Nat.add_le_add ha hb)

open Classical in
/-- Unbundled form of `exists_boundedPathDecomposition`. The `m` indices
represent the paths themselves (not a multiset of endpoint pairs). -/
theorem bounded_end_path_decomposition (G : SimpleGraph V) :
    ∃ m ≤ 2 * Fintype.card V, ∃ (a b : Fin m → V) (p : (i : Fin m) → G.Walk (a i) (b i)),
      (∀ i, a i ≠ b i) ∧ (∀ i, (p i).IsPath) ∧
      (Pairwise fun i j => Disjoint (p i).toSubgraph.edgeSet (p j).toSubgraph.edgeSet) ∧
      (⋃ i, (p i).toSubgraph.edgeSet) = G.edgeSet ∧
      ∀ v, (univ.filter fun i => a i = v ∨ b i = v).card ≤ 6 := by
  obtain ⟨D⟩ := exists_boundedPathDecomposition G
  exact ⟨D.m, D.size_le, D.a, D.b, D.p, D.ends_ne, D.isPath, D.disjoint, D.cover, fun v => D.endpoint_le v⟩

end EGSolve
