import Submission.Proof.WeakSquares

/-! An actual spanning thin-square edge core, proved by finite optimization.
The potential counts unordered physical squares, not arbitrary four-sets. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
namespace WeakSector
attribute [local instance 2000] graphDecidable
variable {V : Type*} [Fintype V]

lemma edge_orientation {K : SimpleGraph V} {q : SquareKey V} (hq : q ∈ squares K)
    {b a : V} (he : s(b,a) ∈ squareEdges q) :
    ∃ u v, IsSquare K (b,a) (v,u) ∧ squareKey (b,a) (v,u) = q := by
  obtain ⟨⟨⟨x,y⟩,⟨z,w⟩⟩,hp,rfl⟩ := mem_image.1 hq
  have hs : IsSquare K (x,y) (z,w) := by simpa [orientations] using hp
  rw [squareEdges_key] at he
  simp only [mem_insert,mem_singleton,Sym2.eq_iff,Prod.mk.injEq] at he
  rcases he with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) |
    (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact ⟨w,z,hs,rfl⟩
  · exact ⟨z,w,hs.swap,by simp [squareKey]⟩
  · exact ⟨y,x,hs.symm,by simp [squareKey]⟩
  · exact ⟨x,y,hs.swap.symm,by simp [squareKey]⟩
  · exact ⟨w,y,hs.transpose,by simp [squareKey]⟩
  · exact ⟨y,w,hs.transpose.swap,by simp [squareKey]⟩
  · exact ⟨z,x,hs.transpose.symm,by simp [squareKey]⟩
  · exact ⟨x,z,hs.transpose.swap.symm,by simp [squareKey]⟩

lemma edgeCellCount_card (G K : SimpleGraph V) (C : ℕ) (b a : V) :
    edgeCellCount G K C b a =
      (univ.filter fun p : V × V => ThinCell G K C b a p.2 p.1).card := by
  unfold edgeCellCount
  calc
    _ = ∑ v : V, (rootPool G K C b a v).card := by
      apply sum_subset (subset_univ _)
      intro v _ hv
      have he : rootPool G K C b a v = ∅ := by
        ext u
        simp only [mem_rootPool,notMem_empty,iff_false]
        intro h
        exact hv (by simpa using h.2.2.2.1)
      simp [he]
    _ = _ := by
      simp only [rootPool,card_eq_sum_ones,sum_filter,Fintype.sum_prod_type,univ_product_univ]

lemma thin_square_edge_charge (G K : SimpleGraph V) (C : ℕ) (b a : V) :
    ((thinSquares G K C).filter fun q => s(b,a) ∈ squareEdges q).card ≤
      edgeCellCount G K C b a := by
  rw [edgeCellCount_card]
  apply (card_le_card (show (thinSquares G K C).filter (fun q => s(b,a) ∈ squareEdges q) ⊆
      (univ.filter fun p : V × V => ThinCell G K C b a p.2 p.1).image
        (fun p => squareKey (b,a) (p.1,p.2)) from ?_)).trans card_image_le
  intro q hq
  obtain ⟨hq,he⟩ := mem_filter.1 hq
  obtain ⟨hq,hthin⟩ := mem_filter.1 hq
  obtain ⟨u,v,hs,hkey⟩ := edge_orientation hq he
  exact mem_image.2 ⟨(v,u),mem_filter.2 ⟨mem_univ _,
    (thinCell_iff_orientation G K C b a u v).2 ⟨hs,hkey.symm ▸ hthin⟩⟩,hkey⟩

lemma delete_thin_squares_cost (G K : SimpleGraph V) (C : ℕ) (b a : V) :
    (thinSquares G K C).card ≤
      (thinSquares G (K.deleteEdges ({s(b,a)} : Finset (Sym2 V))) C).card + edgeCellCount G K C b a := by
  let A := thinSquares G K C
  let H := K.deleteEdges ({s(b,a)} : Finset (Sym2 V))
  let A' := thinSquares G H C
  have hsub : A' ⊆ A := thinSquares_mono G H K C (K.deleteEdges_le _)
  have hcost : A \ A' ⊆ A.filter (fun q => s(b,a) ∈ squareEdges q) := by
    intro q hq
    obtain ⟨hq,hnot⟩ := mem_sdiff.1 hq
    refine mem_filter.2 ⟨hq,?_⟩
    by_contra he
    apply hnot
    obtain ⟨hq,hthin⟩ := mem_filter.1 hq
    refine mem_filter.2 ⟨square_restrict K H hq ?_,hthin⟩
    intro e heq
    change e ∈ (K.deleteEdges ({s(b,a)} : Finset (Sym2 V))).edgeFinset
    rw [SimpleGraph.edgeFinset_deleteEdges]
    exact mem_sdiff.2 ⟨square_edges_subset K hq heq,by
      simpa only [mem_singleton] using (show e ≠ s(b,a) from fun h => he (h ▸ heq))⟩
  have hcnt := (card_le_card hcost).trans (thin_square_edge_charge G K C b a)
  have heq := card_sdiff_add_card_eq_card hsub
  dsimp [A,A',H] at *
  omega

lemma delete_one_edge_card (K : SimpleGraph V) (b a : V) (hba : K.Adj b a) :
    (K.deleteEdges ({s(b,a)} : Finset (Sym2 V))).edgeFinset.card + 1 = K.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset_deleteEdges,sdiff_singleton_eq_erase,
    card_erase_of_mem (SimpleGraph.mem_edgeFinset.2 hba)]
  have hp : 0 < K.edgeFinset.card := card_pos.2 ⟨s(b,a),SimpleGraph.mem_edgeFinset.2 hba⟩
  omega

/-- Caps remain frozen in G while edges are peeled in H. The graph K is
spanning on V, including isolates, and all its edges have the asserted actual
retained-square floor. Existence and loss are both proved. -/
theorem exists_thin_edge_core (G H : SimpleGraph V) (C : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∃ K : SimpleGraph V, K ≤ H ∧
      (∀ b a, K.Adj b a → t ≤ (edgeCellCount G K C b a : ℝ)) ∧
      ((thinSquares G H C).card : ℝ) - t * H.edgeFinset.card ≤ (thinSquares G K C).card := by
  let score (K : SimpleGraph V) : ℝ :=
    (thinSquares G K C).card - t * K.edgeFinset.card
  obtain ⟨K,hK,hmax⟩ := exists_max_image (univ.filter fun K : SimpleGraph V => K ≤ H) score
    (show (univ.filter fun K : SimpleGraph V => K ≤ H).Nonempty from ⟨H,by simp⟩)
  have hKH : K ≤ H := (mem_filter.1 hK).2
  have hm (J : SimpleGraph V) (hJ : J ≤ H) : score J ≤ score K := hmax J (by simp [hJ])
  refine ⟨K,hKH,?_,?_⟩
  · intro b a hba
    have hopt := hm (K.deleteEdges ({s(b,a)} : Finset (Sym2 V))) ((K.deleteEdges_le _).trans hKH)
    have hedge : ((K.deleteEdges ({s(b,a)} : Finset (Sym2 V))).edgeFinset.card : ℝ) + 1 = K.edgeFinset.card := by
      exact_mod_cast delete_one_edge_card K b a hba
    have hcost : ((thinSquares G K C).card : ℝ) ≤
        (thinSquares G (K.deleteEdges ({s(b,a)} : Finset (Sym2 V))) C).card + edgeCellCount G K C b a := by
      exact_mod_cast delete_thin_squares_cost G K C b a
    dsimp [score] at hopt
    nlinarith
  · have hopt := hm H le_rfl
    have hp : 0 ≤ t * (K.edgeFinset.card : ℝ) := mul_nonneg ht (Nat.cast_nonneg _)
    dsimp [score] at hopt
    linarith

end WeakSector
