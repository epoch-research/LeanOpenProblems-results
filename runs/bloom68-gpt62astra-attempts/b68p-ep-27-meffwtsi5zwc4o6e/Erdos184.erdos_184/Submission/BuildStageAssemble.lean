import Submission.BuildStageBag

/-! Sum the two cost accounts over the edge-disjoint list of bags. -/

namespace EG.StageProof

private lemma split_sdiff {E F X Y : ES} (hd : Disjoint E F) (hx : X ⊆ E) (hy : Y ⊆ F) :
    (E ∪ F) \ (X ∪ Y) = (E \ X) ∪ (F \ Y) := by
  ext e
  have h₁ : e ∈ X → e ∈ E := fun he ↦ hx he
  have h₂ : e ∈ Y → e ∈ F := fun he ↦ hy he
  have h₃ : e ∈ E → e ∉ F := fun he ↦ Finset.disjoint_left.mp hd he
  simp only [Finset.mem_union, Finset.mem_sdiff]; tauto

private lemma cost_union_real {X Y : ES} (h : Disjoint X Y) :
    (cost (X ∪ Y) : ℝ) ≤ (cost X : ℝ) + cost Y := by exact_mod_cast cost_union h

/-- Addition of two accounts on disjoint edge sets. For the repair field we split
an arbitrary `U` rather than assume that partition cost is monotone. -/
private lemma join_accounts {E F R T J K : ES} {n k : ℕ} {C m : ℝ}
    (a : Account E R J n C m) (b : Account F T K k C m) (hd : Disjoint E F) :
    Account (E ∪ F) (R ∪ T) (J ∪ K) (n+k) C m := by
  have hj : J ⊆ E := a.subJ.trans Finset.sdiff_subset
  have hk : K ⊆ F := b.subJ.trans Finset.sdiff_subset
  refine ⟨Finset.union_subset_union a.subR b.subR, ?_, ?_, ?_, ?_⟩
  · rw [split_sdiff hd a.subR b.subR]
    exact Finset.union_subset_union a.subJ b.subJ
  · rw [Nat.cast_add, mul_add]
    calc ((J ∪ K).card : ℝ) ≤ (J.card : ℝ) + K.card := by exact_mod_cast Finset.card_union_le J K
         _ ≤ _ := add_le_add a.sizeJ b.sizeJ
  · have eqn : (R ∪ T) ∪ (J ∪ K) = (R ∪ J) ∪ (T ∪ K) := by ac_rfl
    rw [eqn, split_sdiff hd (Finset.union_subset a.subR hj) (Finset.union_subset b.subR hk),
      Nat.cast_add, mul_add]
    exact (cost_union_real (hd.mono Finset.sdiff_subset Finset.sdiff_subset)).trans (add_le_add a.paid b.paid)
  · intro U hU
    have cover : (U ∩ R) ∪ (U ∩ T) = U :=
      (Finset.inter_union_distrib_left U R T).symm.trans (Finset.inter_eq_left.mpr hU)
    have dis : Disjoint (U ∩ R) (U ∩ T) :=
      hd.mono (Finset.inter_subset_right.trans a.subR) (Finset.inter_subset_right.trans b.subR)
    rw [← cover, Nat.cast_add, mul_add]
    exact (cost_union_real dis).trans (add_le_add (a.repair _ Finset.inter_subset_right)
      (b.repair _ Finset.inter_subset_right))

private lemma preserves_mono {q : ℝ} {E R T : ES} (h : Preserves q E R) (sub : R ⊆ T) :
    Preserves q E T := fun x hx ↦ (h x hx).trans (Nat.cast_le.mpr (deg_mono sub x))

/-- Add all the accounts, retaining the degree guarantee for each bag's input. -/
theorem collect {q C m : ℝ} (bs : List Bag) (hd : bs.Pairwise fun b c ↦ Disjoint b.2 c.2)
    (localAcc : ∀ b ∈ bs, ∃ R J, Account b.2 R J b.1.card C m ∧ Preserves q b.2 R) :
    ∃ R J, Account (bagEdges bs) R J (bagOrder bs) C m ∧ ∀ b ∈ bs, Preserves q b.2 R := by
  induction bs with
  | nil =>
    refine ⟨∅, ∅, ?_, by simp⟩
    simp only [bagEdges, bagOrder, List.toFinset_nil, Finset.biUnion_empty, List.map_nil, List.sum_nil]
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro U hU; simp [Finset.subset_empty.mp hU]
  | cons b bs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hd
    obtain ⟨R, J, a, high⟩ := localAcc b List.mem_cons_self
    obtain ⟨T, K, tail, highs⟩ := ih htail fun c hc ↦ localAcc c (List.mem_cons_of_mem _ hc)
    have dis : Disjoint b.2 (bagEdges bs) := by
      apply Finset.disjoint_left.mpr
      intro e he het
      obtain ⟨c, hc, hec⟩ := mem_bagEdges.mp het
      exact Finset.disjoint_left.mp (hhead c hc) he hec
    refine ⟨R ∪ T, J ∪ K, ?_, ?_⟩
    · rw [show bagEdges (b :: bs) = b.2 ∪ bagEdges bs by simp [bagEdges], bagOrder_cons]
      exact join_accounts a tail dis
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact preserves_mono high Finset.subset_union_left
      · exact preserves_mono (highs c hc) Finset.subset_union_right

end EG.StageProof
