import Submission.Proof.SingleWeakPhysical
import Submission.Proof.SingleWeakDefinitions

/-! A selected orientation of the thin root diagonal. The larger square
family used in the core caps ONLY its black diagonal by H and its root
by C. Recovering cells uses the black shore, never the opposite floor. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable
variable {V : Type*} [Fintype V]

noncomputable def blackPair (χ : V → Bool) (p : Sym2 V) : Prop := ∀ v ∈ p.toFinset, χ v = false
@[simp] lemma blackPair_mk (χ : V → Bool) (x y : V) : blackPair χ s(x,y) ↔ χ x = false ∧ χ y = false := by
  simp [blackPair,Sym2.toFinset_mk_eq]

noncomputable def selectedKey (G : SimpleGraph V) (χ : V → Bool) (C H : ℕ) : SquareKey V → Prop :=
  Sym2.lift ⟨fun p q =>
    (blackPair χ p ∧ pairCodeg G p ≤ H ∧ pairCodeg G q ≤ C) ∨
    (blackPair χ q ∧ pairCodeg G q ≤ H ∧ pairCodeg G p ≤ C),fun _ _ => propext or_comm⟩

noncomputable def selectedSquares (G K : SimpleGraph V) (χ : V → Bool) (C H : ℕ) :=
  (squares K).filter (selectedKey G χ C H)

lemma selectedKey_black {G K : SimpleGraph V} {χ : V → Bool} {C H : ℕ}
    (hχ : K.IsBipartiteWith {v | χ v = false} {v | χ v = true}) {b a u v : V}
    (hb : χ b = false) (hs : IsSquare K (b,a) (v,u)) :
    selectedKey G χ C H (squareKey (b,a) (v,u)) ↔ codeg G b u ≤ H ∧ codeg G a v ≤ C := by
  have ha : χ a = true := hχ.mem_of_mem_adj hb hs.2.2.2.2.2.2.1
  have hu : χ u = false := hχ.mem_of_mem_adj' ha hs.2.2.2.2.2.2.2.2.2.symm
  change ((blackPair χ s(b,u) ∧ codeg G b u ≤ H ∧ codeg G a v ≤ C) ∨
    (blackPair χ s(a,v) ∧ codeg G a v ≤ H ∧ codeg G b u ≤ C)) ↔ _
  simp [hb,ha,hu]

lemma cell_iff_orientation (G K : SimpleGraph V) (C H : ℕ) (b a u v : V) :
    Cell G K C H b a u v ↔
      IsSquare K (b,a) (v,u) ∧ codeg G b u ≤ H ∧ codeg G a v ≤ C := by
  constructor
  · rintro ⟨hbu,hav,hba,hbv,hua,huv,hc1,hc2⟩
    exact ⟨⟨hba.ne,hbv.ne,hbu,hav,hua.ne.symm,huv.ne.symm,hba,huv.symm,hbv,hua.symm⟩,hc1,hc2⟩
  · rintro ⟨⟨_,_,hbu,hav,_,_,hba,hvu,hbv,hau⟩,hc1,hc2⟩
    exact ⟨hbu,hav,hba,hbv,hau.symm,hvu.symm,hc1,hc2⟩

lemma selectedSquares_mono (G H K : SimpleGraph V) (χ : V → Bool) (C L : ℕ) (hHK : H ≤ K) :
    selectedSquares G H χ C L ⊆ selectedSquares G K χ C L := by
  intro q hq
  obtain ⟨hq,hthin⟩ := mem_filter.1 hq
  exact mem_filter.2 ⟨square_restrict H K hq ((square_edges_subset H hq).trans
    (SimpleGraph.edgeFinset_mono hHK)),hthin⟩

lemma bipartite_mono (K H : SimpleGraph V) (hKH : K ≤ H) (X Y : Set V)
    (hXY : H.IsBipartiteWith X Y) : K.IsBipartiteWith X Y :=
  ⟨hXY.disjoint,fun _ _ h => hXY.mem_of_adj (hKH h)⟩

lemma edgeCellCount_card (G K : SimpleGraph V) (C H : ℕ) (b a : V) :
    edgeCellCount G K C H b a =
      (univ.filter fun p : V × V => Cell G K C H b a p.2 p.1).card := by
  unfold edgeCellCount
  calc
    _ = ∑ v : V, (rootPool G K C H b a v).card := by
      apply sum_subset (subset_univ _)
      intro v _ hv
      have he : rootPool G K C H b a v = ∅ := by
        ext u
        simp only [mem_rootPool,notMem_empty,iff_false]
        intro h
        exact hv (by simpa using h.2.2.2.1)
      simp [he]
    _ = _ := by
      simp only [rootPool,card_eq_sum_ones,sum_filter,Fintype.sum_prod_type,univ_product_univ]

lemma selected_square_edge_charge (G K : SimpleGraph V) (χ : V → Bool) (C H : ℕ)
    (hχ : K.IsBipartiteWith {v | χ v = false} {v | χ v = true}) (b a : V) (hb : χ b = false) :
    ((selectedSquares G K χ C H).filter fun q => s(b,a) ∈ squareEdges q).card ≤
      edgeCellCount G K C H b a := by
  rw [edgeCellCount_card]
  apply (card_le_card (show (selectedSquares G K χ C H).filter (fun q => s(b,a) ∈ squareEdges q) ⊆
      (univ.filter fun p : V × V => Cell G K C H b a p.2 p.1).image
        (fun p => squareKey (b,a) (p.1,p.2)) from ?_)).trans card_image_le
  intro q hq
  obtain ⟨hq,he⟩ := mem_filter.1 hq
  obtain ⟨hq,hthin⟩ := mem_filter.1 hq
  obtain ⟨u,v,hs,hkey⟩ := WeakSector.edge_orientation hq he
  exact mem_image.2 ⟨(v,u),mem_filter.2 ⟨mem_univ _,
    (cell_iff_orientation G K C H b a u v).2 ⟨hs,(selectedKey_black hχ hb hs).1 (hkey.symm ▸ hthin)⟩⟩,hkey⟩

lemma delete_selected_squares_cost (G K : SimpleGraph V) (χ : V → Bool) (C H : ℕ)
    (hχ : K.IsBipartiteWith {v | χ v = false} {v | χ v = true}) (b a : V) (hb : χ b = false) :
    (selectedSquares G K χ C H).card ≤
      (selectedSquares G (K.deleteEdges ({s(b,a)} : Finset (Sym2 V))) χ C H).card + edgeCellCount G K C H b a := by
  let A := selectedSquares G K χ C H
  let J := K.deleteEdges ({s(b,a)} : Finset (Sym2 V))
  let A' := selectedSquares G J χ C H
  have hsub : A' ⊆ A := selectedSquares_mono G J K χ C H (K.deleteEdges_le _)
  have hcost : A \ A' ⊆ A.filter (fun q => s(b,a) ∈ squareEdges q) := by
    intro q hq
    obtain ⟨hq,hnot⟩ := mem_sdiff.1 hq
    refine mem_filter.2 ⟨hq,?_⟩
    by_contra he
    apply hnot
    obtain ⟨hq,hthin⟩ := mem_filter.1 hq
    refine mem_filter.2 ⟨square_restrict K J hq ?_,hthin⟩
    intro e heq
    change e ∈ (K.deleteEdges ({s(b,a)} : Finset (Sym2 V))).edgeFinset
    rw [SimpleGraph.edgeFinset_deleteEdges]
    exact mem_sdiff.2 ⟨square_edges_subset K hq heq,by
      simpa only [mem_singleton] using (show e ≠ s(b,a) from fun h => he (h ▸ heq))⟩
  have hcnt := (card_le_card hcost).trans (selected_square_edge_charge G K χ C H hχ b a hb)
  have heq := card_sdiff_add_card_eq_card hsub
  dsimp [A,A',J] at *
  omega

/-- An actual selective core. The floor is ONLY for black-oriented edges. -/
theorem exists_selected_edge_core (G J : SimpleGraph V) (χ : V → Bool) (C H : ℕ)
    (hχ : J.IsBipartiteWith {v | χ v = false} {v | χ v = true}) (t : ℝ) (ht : 0 ≤ t) :
    ∃ K : SimpleGraph V, K ≤ J ∧
      (∀ b a, χ b = false → K.Adj b a → t ≤ (edgeCellCount G K C H b a : ℝ)) ∧
      ((selectedSquares G J χ C H).card : ℝ) - t * J.edgeFinset.card ≤ (selectedSquares G K χ C H).card := by
  let score (K : SimpleGraph V) : ℝ := (selectedSquares G K χ C H).card - t * K.edgeFinset.card
  obtain ⟨K,hK,hmax⟩ := exists_max_image (univ.filter fun K : SimpleGraph V => K ≤ J) score
    (show (univ.filter fun K : SimpleGraph V => K ≤ J).Nonempty from ⟨J,by simp⟩)
  have hKJ : K ≤ J := (mem_filter.1 hK).2
  have hm (L : SimpleGraph V) (hL : L ≤ J) : score L ≤ score K := hmax L (by simp [hL])
  refine ⟨K,hKJ,?_,?_⟩
  · intro b a hb hba
    have hopt := hm (K.deleteEdges ({s(b,a)} : Finset (Sym2 V))) ((K.deleteEdges_le _).trans hKJ)
    have hedge : ((K.deleteEdges ({s(b,a)} : Finset (Sym2 V))).edgeFinset.card : ℝ) + 1 = K.edgeFinset.card := by
      exact_mod_cast WeakSector.delete_one_edge_card K b a hba
    have hcost : ((selectedSquares G K χ C H).card : ℝ) ≤
        (selectedSquares G (K.deleteEdges ({s(b,a)} : Finset (Sym2 V))) χ C H).card + edgeCellCount G K C H b a := by
      exact_mod_cast delete_selected_squares_cost G K χ C H (bipartite_mono K J hKJ _ _ hχ) b a hb
    dsimp [score] at hopt
    nlinarith
  · have hopt := hm J le_rfl
    have hp : 0 ≤ t * (K.edgeFinset.card : ℝ) := mul_nonneg ht (Nat.cast_nonneg _)
    dsimp [score] at hopt
    linarith

end SingleWeak
