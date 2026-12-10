import Submission.RoughGreedy

/-! Count the uncovered edges: separated by the cut, incident with the
reserve, or trimmed from the ends of a path. -/

open SimpleGraph Finset
namespace Weighted184.Rough
universe u
variable {V : Type u} [Fintype V]

open Classical in
private theorem card_touching (G : SimpleGraph V) (U : Finset V) :
    (touching G U).edgeFinset.card ≤ U.card * Fintype.card V := by
  classical
  let E := (U ×ˢ (univ : Finset V)).image fun p => s(p.1,p.2)
  have sub : (touching G U).edgeFinset ⊆ E := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      have h : (touching G U).Adj x y := mem_edgeFinset.mp he
      rcases h.2 with hx|hy
      · exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩
      · exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,mem_univ _⟩,Sym2.eq_swap⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

open Classical in
private theorem count_rest {G : SimpleGraph V} {s : ℕ} (D : CutPartition G s) (U : Finset V)
    {Q : Blocks V} {E : Finset (Sym2 V)} (h : (mainGraph D U).edgeSet ⊆ used Q ∪ ↑E) :
    (rest G Q).edgeFinset.card ≤ s*Fintype.card V*Nat.log 2 (Fintype.card V) + U.card*Fintype.card V + E.card := by
  classical
  have sub : (rest G Q).edgeFinset ⊆ (D.crossingGraph.edgeFinset ∪ (touching G U).edgeFinset) ∪ E := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      obtain ⟨hxy,hfree⟩ := deleteEdges_adj.mp (mem_edgeFinset.mp he : (rest G Q).Adj x y)
      by_cases hcut : D.partition.part x = D.partition.part y
      · by_cases hU : x ∈ U ∨ y ∈ U
        · exact mem_union_left _ (mem_union_right _ (mem_edgeFinset.mpr (show (touching G U).Adj x y from ⟨hxy,hU⟩)))
        · have ha : (mainGraph D U).Adj x y := ⟨hxy,fun hh => hU (Or.inl hh),fun hh => hU (Or.inr hh),hcut⟩
          exact mem_union_right _ ((h ha).resolve_left hfree)
      · exact mem_union_left _ (mem_union_left _ (mem_edgeFinset.mpr (show D.crossingGraph.Adj x y from ⟨hxy,hcut⟩)))
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add D.crossing_edges_le (card_touching G U))) _))

open Classical in
/-- Integer-scale stripping from a linear path decomposition *just on this
vertex type*. The cut partition is constructed internally. -/
theorem strip_scaled (G : SimpleGraph V) {A k : ℕ} (hk : 200 ≤ k) (hA : A ≤ k) (hn : Fintype.card V ≤ k^31)
    (paths : ∀ H : SimpleGraph V,
      ∃ (P : Blocks V) (m : ℕ) (a b : Fin m → V) (p : ∀ i, H.Walk (a i) (b i)),
        Packing H P ∧ P.card + m ≤ A * Fintype.card V ∧ (∀ i, (p i).IsPath) ∧
        (∀ i, Disjoint (p i).toSubgraph.edgeSet (used P)) ∧
        (∀ i j, i ≠ j → Disjoint (p i).toSubgraph.edgeSet (p j).toSubgraph.edgeSet) ∧
        (∀ e ∈ H.edgeSet, e ∈ used P ∨ ∃ i, e ∈ (p i).toSubgraph.edgeSet)) :
    ∃ Q : Blocks V, Packing G Q ∧ Q.card ≤ A * Fintype.card V ∧
      (rest G Q).edgeFinset.card ≤ (Nat.log 2 (Fintype.card V)+1+3*A)*(k^29*Fintype.card V) := by
  classical
  obtain ⟨D⟩ := nonempty_cutPartition G (k^29)
  obtain ⟨U,hU,serve⟩ := exists_service D hk hn
  obtain ⟨P,m,a,b,p,hP,hPm,hp,hf,hdis,hcov⟩ := paths (mainGraph D U)
  have hmn : m ≤ A * Fintype.card V := by omega
  have hm : m ≤ k^32 := (hmn.trans (Nat.mul_le_mul hA hn)).trans_eq (pow_succ' ..).symm
  have cap : 2*(m*k^7) ≤ k^20*k^20 := calc
    _ ≤ k*(k^32*k^7) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hm)
    _ = _ := by ring
  have hk0 : 0 < k := by omega
  obtain ⟨Q,E,hQ,hQc,hE,hcover⟩ := pack_main serve (pow_pos hk0 20) cap P p hP hp hf hdis hcov
  have h20 := Nat.pow_le_pow_right hk0 (by decide : 20 ≤ 29)
  have h1 := Nat.one_le_pow 29 k hk0
  refine ⟨Q,hQ,hQc.trans hPm,?_⟩
  calc
    _ ≤ k^29*Fintype.card V*Nat.log 2 (Fintype.card V) + U.card*Fintype.card V + E.card := count_rest D U hcover
    _ ≤ k^29*Fintype.card V*Nat.log 2 (Fintype.card V) + k^29*Fintype.card V + (A*Fintype.card V)*(3*k^29) :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hU) _) (hE.trans (Nat.mul_le_mul hmn (by omega)))
    _ = _ := by ring

end Weighted184.Rough
