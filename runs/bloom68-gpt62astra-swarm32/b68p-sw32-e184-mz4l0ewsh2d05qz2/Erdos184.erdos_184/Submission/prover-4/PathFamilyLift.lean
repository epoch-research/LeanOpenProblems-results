import FormalConjecturesUtil

/-! A bounded path packing in a spanning restriction, omitting short paths. -/
noncomputable section
namespace Erdos184Aux
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The edges of `G` with both endpoints in `X`, in the original edge type. -/
noncomputable def xxEdges (G : SimpleGraph V) (X : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ X)

@[simp] theorem mem_xxEdges {G : SimpleGraph V} {X : Finset V} {e : Sym2 V} :
    e ∈ xxEdges G X ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ X := by
  classical
  simp [xxEdges]

/-- The form of the unrestricted small-path oracle used for localization. -/
def HasSmallPathFamily (K : SimpleGraph V) : Prop :=
    ∃ (k : ℕ) (a b : Fin k → V) (p : ∀ i, K.Walk (a i) (b i)),
      k ≤ 2 * Fintype.card V ∧ (∀ i, (p i).IsPath) ∧
      (∀ v, (univ.filter (fun i => a i = v)).card + (univ.filter (fun i => b i = v)).card ≤ 4) ∧
      Pairwise (fun i j => Disjoint (p i).edgeSet (p j).edgeSet) ∧
      (K.edgeSet \ ⋃ i, (p i).edgeSet).ncard ≤ 2 * Fintype.card V

private lemma card_filter_precomp_le {I J : Type*} [Fintype I] [Fintype J]
    {f : I → J} (hf : Function.Injective f) (q : J → Prop) :
    (univ.filter (fun i => q (f i))).card ≤ (univ.filter q).card := by
  classical
  refine Finset.card_le_card_of_injOn f ?_ hf.injOn
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩

omit [Fintype V] in
private lemma edgeSet_ncard_le_length {K : SimpleGraph V} {a b : V} (p : K.Walk a b) :
    p.edgeSet.ncard ≤ p.length := by
  classical
  rw [← p.coe_edges_toFinset, Set.ncard_coe_finset, ← p.length_edges]
  exact p.edges.toFinset_card_le

/-- Restrict a small-path oracle to an internal edge set. The surviving paths all
have at least two edges, so a return path outside `X` closes each one to a cycle. -/
theorem exists_long_paths_in (G : SimpleGraph V) (X : Finset V)
    (horacle : ∀ K : SimpleGraph V, HasSmallPathFamily K) :
    ∃ (k : ℕ) (a b : Fin k → V) (p : ∀ i, G.Walk (a i) (b i)),
      k ≤ 2 * Fintype.card V ∧
      (∀ i, (p i).IsPath ∧ 1 < (p i).length ∧ ∀ v ∈ (p i).support, v ∈ X) ∧
      (∀ v, (univ.filter (fun i => a i = v)).card + (univ.filter (fun i => b i = v)).card ≤ 4) ∧
      Pairwise (fun i j => Disjoint (p i).edgeSet (p j).edgeSet) ∧
      (∀ i, (p i).edges.toFinset ⊆ xxEdges G X) ∧
      ((xxEdges G X : Set (Sym2 V)) \ ⋃ i, (p i).edgeSet).ncard ≤ 4 * Fintype.card V := by
  classical
  let K : SimpleGraph V := fromEdgeSet (xxEdges G X : Set (Sym2 V))
  have hK : K.edgeSet = xxEdges G X := by
    ext e
    simp only [K, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    exact ⟨And.left, fun h ↦ ⟨h, G.edgeSet_subset_compl_diagSet (mem_xxEdges.mp h).1⟩⟩
  have hle : K ≤ G := by
    apply edgeSet_subset_edgeSet.mp
    rw [hK]
    exact fun _ he ↦ (mem_xxEdges.mp he).1
  obtain ⟨k, a, b, p, hk, hp, hend, hdisj, hun⟩ := horacle K
  let T := univ.filter (fun i : Fin k => 1 < (p i).length)
  let q := (Fintype.equivFin T).symm
  let f : Fin (Fintype.card T) → Fin k := fun j ↦ (q j).1
  have hf : Function.Injective f := Subtype.coe_injective.comp q.injective
  have hlen (j) : 1 < (p (f j)).length := (mem_filter.mp (q j).2).2
  let p' (j : Fin (Fintype.card T)) : G.Walk (a (f j)) (b (f j)) := (p (f j)).mapLe hle
  have hs (i) {e : Sym2 V} (he : e ∈ (p i).edges) : e ∈ xxEdges G X := by
    change e ∈ (xxEdges G X : Set _)
    rw [← hK]
    exact (p i).edges_subset_edgeSet he
  refine ⟨Fintype.card T, a ∘ f, b ∘ f, p', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by simpa using Fintype.card_le_of_injective f hf) hk
  · intro i
    refine ⟨(hp _).mapLe hle, ?_, ?_⟩
    · simpa only [p', Walk.length_mapLe] using hlen i
    · intro v hv
      have hn := Walk.not_nil_iff_lt_length.2 ((hlen i).trans' (by decide : 0 < 1))
      simp only [p', Walk.support_mapLe_eq_support] at hv
      obtain ⟨e, he, hv⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hn).mp hv
      exact (mem_xxEdges.mp (hs _ he)).2 v hv
  · intro v
    exact le_trans (Nat.add_le_add (card_filter_precomp_le hf (fun i ↦ a i = v))
      (card_filter_precomp_le hf (fun i ↦ b i = v))) (hend v)
  · intro i j hij
    simpa only [p', Walk.edgeSet_mapLe_eq_edgeSet] using hdisj (hf.ne hij)
  · intro i e he
    simp only [p', Walk.edges_mapLe_eq_edges, List.mem_toFinset] at he
    exact hs _ he
  · let Short (i : Fin k) : Set (Sym2 V) := if 1 < (p i).length then ∅ else (p i).edgeSet
    have hscard (i) : (Short i).ncard ≤ 1 := by
      dsimp [Short]
      split
      · simp
      · exact le_trans (edgeSet_ncard_le_length _) (by omega)
    have hshort : (⋃ i, Short i).ncard ≤ k := calc
      _ ≤ ∑ i, (Short i).ncard := Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum (fun i _ => hscard i)
      _ = _ := by simp
    have hsub : (xxEdges G X : Set (Sym2 V)) \ ⋃ i, (p' i).edgeSet ⊆
        (K.edgeSet \ ⋃ i, (p i).edgeSet) ∪ ⋃ i, Short i := by
      rintro e ⟨he, hnone⟩
      by_cases h : e ∈ ⋃ i, (p i).edgeSet
      · obtain ⟨i, hei⟩ := Set.mem_iUnion.mp h
        by_cases hl : 1 < (p i).length
        · have hi : i ∈ T := mem_filter.mpr ⟨mem_univ _, hl⟩
          obtain ⟨j,hj⟩ := q.surjective (⟨i, hi⟩ : T)
          have hfj : f j = i := congrArg Subtype.val hj
          apply False.elim <| hnone ?_
          apply Set.mem_iUnion.mpr
          refine ⟨j, ?_⟩
          change e ∈ ((p (f j)).mapLe hle).edgeSet
          rw [Walk.edgeSet_mapLe_eq_edgeSet, hfj]
          exact hei
        · right
          exact Set.mem_iUnion.mpr ⟨i, by simpa [Short, hl] using hei⟩
      · left
        exact ⟨hK.symm ▸ he,h⟩
    exact (Set.ncard_le_ncard hsub).trans <| (Set.ncard_union_le _ _).trans <|
      (Nat.add_le_add hun hshort).trans (by omega)

end Erdos184Aux
