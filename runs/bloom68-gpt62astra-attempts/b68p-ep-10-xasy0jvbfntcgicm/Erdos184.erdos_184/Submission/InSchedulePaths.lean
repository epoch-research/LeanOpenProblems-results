import Submission.RoutingDefs

/-! The path indices for all the induced graphs on `T ∩ B`. Paths are lifted
by the subtype embedding; different blocks can never claim the same edge. -/

open SimpleGraph Finset Function
namespace EGSolve.Pool.InSchedule
noncomputable section

variable {V : Type*}

/-- Choose the decomposition on the actual vertex set `W`, so its path
count is bounded by `2 * W.card`, not by twice the ambient order. -/
def decomp (G : SimpleGraph V) (W : Finset V) : BoundedPathDecomposition (G.induce (W : Set V)) :=
  (exists_boundedPathDecomposition _).some

private abbrev incl (G : SimpleGraph V) (W : Finset V) : G.induce (W : Set V) →g G :=
  ⟨Subtype.val, fun {_ _} h => h⟩

def liftPath (G : SimpleGraph V) (W : Finset V) (i : Fin (decomp G W).m) :
    G.Walk ((decomp G W).a i).val ((decomp G W).b i).val :=
  ((decomp G W).p i).map (incl G W)

private theorem lift_mem {G : SimpleGraph V} {W : Finset V} {i : Fin (decomp G W).m} {v : V}
    (h : v ∈ (liftPath G W i).support) : v ∈ W := by
  rw [liftPath, Walk.support_map, List.mem_map] at h
  obtain ⟨x, _, rfl⟩ := h
  exact x.prop

private theorem lift_disjoint (G : SimpleGraph V) (W : Finset V) :
    Pairwise fun i j => Disjoint (liftPath G W i).toSubgraph.edgeSet
      (liftPath G W j).toSubgraph.edgeSet := by
  intro i j hij
  have h := (decomp G W).disjoint hij
  simp only [Walk.edgeSet_toSubgraph] at h ⊢
  simp only [liftPath, Walk.edgeSet_map]
  exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) h

private theorem lift_covers {G : SimpleGraph V} {W : Finset V} {x y : V}
    (hxy : G.Adj x y) (hx : x ∈ W) (hy : y ∈ W) :
    ∃ i, (liftPath G W i).toSubgraph.Adj x y := by
  let x' : W := ⟨x, hx⟩
  let y' : W := ⟨y, hy⟩
  have he : s(x', y') ∈ (G.induce (W : Set V)).edgeSet := hxy
  rw [← (decomp G W).cover, Set.mem_iUnion] at he
  obtain ⟨i, hi⟩ := he
  refine ⟨i, Subgraph.mem_edgeSet.mp ?_⟩
  rw [Walk.edgeSet_toSubgraph] at hi ⊢
  rw [liftPath, Walk.edgeSet_map]
  exact ⟨s(x', y'), hi, rfl⟩

open Classical in
private abbrev sites (T B : Finset V) := T ∩ B

/-- One index per path, tagged by its block. -/
abbrev Idx (G : SimpleGraph V) (T : Finset V) (P : Finset (Finset V)) :=
  Σ B : P, Fin (decomp G (sites T B.val)).m

variable {G : SimpleGraph V} {T : Finset V} {P : Finset (Finset V)}

abbrev first (i : Idx G T P) : V := ((decomp G (sites T i.1.val)).a i.2).val
abbrev last (i : Idx G T P) : V := ((decomp G (sites T i.1.val)).b i.2).val
abbrev path (i : Idx G T P) : G.Walk (first i) (last i) := liftPath G (sites T i.1.val) i.2

theorem path_shape (i : Idx G T P) : (path i).IsPath ∧ first i ≠ last i ∧
    ∀ v ∈ (path i).support, v ∈ T ∧ v ∈ i.1.val := by
  classical
  let H := decomp G (sites T i.1.val)
  exact ⟨(H.isPath i.2).map Subtype.val_injective, Subtype.val_injective.ne (H.ends_ne i.2),
    fun _ hv => mem_inter.mp (lift_mem hv)⟩

theorem path_disjoint (hp : (P : Set (Finset V)).PairwiseDisjoint id) :
    Pairwise fun i j : Idx G T P => Disjoint (path i).toSubgraph.edgeSet
      (path j).toSubgraph.edgeSet := by
  classical
  rintro ⟨B, i⟩ ⟨C, j⟩ hne
  by_cases h : B = C
  · subst C
    exact lift_disjoint G _ (fun hij => hne (congrArg (Sigma.mk B) hij))
  · apply Set.disjoint_left.mpr
    rintro ⟨x, y⟩ hi hj
    have hx := lift_mem (Walk.mem_support_of_adj_toSubgraph (Subgraph.mem_edgeSet.mp hi))
    have hy := lift_mem (Walk.mem_support_of_adj_toSubgraph (Subgraph.mem_edgeSet.mp hj))
    exact Finset.disjoint_left.mp (hp B.prop C.prop (Subtype.val_injective.ne h))
      (mem_inter.mp hx).2 (mem_inter.mp hy).2

theorem path_total : (⨆ i : Idx G T P, (path i).toSubgraph.spanningCoe) = inside G T P := by
  classical
  ext x y
  rw [SimpleGraph.iSup_adj]
  constructor
  · rintro ⟨i, hi⟩
    have hadj : (path i).toSubgraph.Adj x y := hi
    have hx := (path_shape i).2.2 x (Walk.mem_support_of_adj_toSubgraph hadj)
    have hy := (path_shape i).2.2 y (Walk.mem_support_of_adj_toSubgraph hadj.symm)
    exact ⟨hadj.adj_sub, hx.1, hy.1, i.1.val, i.1.prop, hx.2, hy.2⟩
  · rintro ⟨hxy, hx, hy, B, hB, hxB, hyB⟩
    obtain ⟨i, hi⟩ := lift_covers hxy (mem_inter.mpr ⟨hx, hxB⟩) (mem_inter.mpr ⟨hy, hyB⟩)
    exact ⟨⟨⟨B, hB⟩, i⟩, hi⟩

/-- Summing the local size estimates charges each terminal in at most one block. -/
theorem card_idx_le [Fintype V] (hp : (P : Set (Finset V)).PairwiseDisjoint id) :
    Fintype.card (Idx G T P) ≤ 2 * Fintype.card V := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ B : P, 2 * (T ∩ B.val).card := by
      apply sum_le_sum
      intro B _
      exact (decomp G (T ∩ B.val)).size_le.trans_eq
        (congrArg (2 * ·) (Fintype.card_coe (T ∩ B.val)))
    _ = 2 * (∑ B ∈ P, (T ∩ B).card) := by rw [← mul_sum, sum_coe_sort P (fun B => (T ∩ B).card)]
    _ ≤ 2 * Fintype.card V := by
      rw [← card_biUnion (t := fun B => T ∩ B) (fun A hA B hB hn =>
        (hp hA hB hn).mono inter_subset_right inter_subset_right)]
      exact Nat.mul_le_mul_left _ (card_le_univ _)

end
end EGSolve.Pool.InSchedule
