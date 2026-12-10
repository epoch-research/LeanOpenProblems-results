import Submission.Dyadic

/-! # Reduction to even subgraphs

A maximum-size even subgraph leaves a forest. Give each edge of the forest its own
piece to extend a bound for the even subgraph to the whole graph.
-/

open SimpleGraph

namespace Erdos184.Core

variable {V : Type*} [Fintype V]

/-- Combine partitions of two edge-disjoint graphs on the same vertex type. -/
theorem Bound.sup_of_disjoint {A B : SimpleGraph V} {a b : ℕ}
    (hA : Bound A a) (hB : Bound B b) (hAB : Disjoint A B) : Bound (A ⊔ B) (a + b) := by
  classical
  obtain ⟨S, hS, hdS, huS, hcS⟩ := hA
  obtain ⟨T, hT, hdT, huT, hcT⟩ := hB
  have cross {s t} (hs : s ∈ S) (ht : t ∈ T) : Disjoint s t :=
    Disjoint.mono (hS s hs).subset (hT t ht).subset (disjoint_edgeFinset.mpr hAB)
  refine ⟨S ∪ T, ?_, ?_, ?_, (Finset.card_union_le _ _).trans (Nat.add_le_add hcS hcT)⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact (hS s hs).mono le_sup_left
    · exact (hT s hs).mono le_sup_right
  · intro s hs t ht hne
    rcases Finset.mem_union.mp hs with hs | hs <;> rcases Finset.mem_union.mp ht with ht | ht
    · exact hdS s hs t ht hne
    · exact cross hs ht
    · exact (cross ht hs).symm
    · exact hdT s hs t ht hne
  · rw [Finset.union_biUnion, huS, huT]
    convert! (edgeFinset_sup (G₁ := A) (G₂ := B)).symm

open scoped Classical in
private theorem even_degree_of_isCycles {C : SimpleGraph V} (hC : C.IsCycles) (v : V) :
    Even (C.degree v) := by
  by_cases hv : (C.neighborSet v).Nonempty
  · change Even (C.neighborSet v).toFinset.card
    rw [← Set.ncard_eq_toFinset_card', hC hv]
    decide
  · have hz : C.degree v = 0 := Nat.eq_zero_of_not_pos (fun h ↦ hv (degree_pos_iff_nonempty.mp h))
    rw [hz]
    exact Even.zero

open scoped Classical in
/-- A finite graph has an even spanning subgraph whose edge complement in it is acyclic. -/
theorem exists_even_subgraph_acyclic_sdiff (G : SimpleGraph V) :
    ∃ H ≤ G, (∀ v, Even (H.degree v)) ∧ (G \ H).IsAcyclic := by
  classical
  let S : Set (SimpleGraph V) := {H | H ≤ G ∧ ∀ v, Even (H.degree v)}
  have hbot : (⊥ : SimpleGraph V) ∈ S :=
    ⟨bot_le, fun v ↦ by simp [degree]⟩
  obtain ⟨H, ⟨hHG, hH⟩, hmax⟩ := S.exists_max_image (fun K ↦ K.edgeFinset.card)
    S.toFinite ⟨⊥, hbot⟩
  refine ⟨H, hHG, hH, ?_⟩
  intro v p hp
  let C := p.toSubgraph.spanningCoe
  have hC : C ≤ G \ H := p.toSubgraph.spanningCoe_le
  have hd : Disjoint H C := disjoint_sdiff_self_right.mono_right hC
  have hsup : H ⊔ C ∈ S := by
    refine ⟨sup_le hHG (hC.trans sdiff_le), fun w ↦ ?_⟩
    have hdeg : (H ⊔ C).degree w = H.degree w + C.degree w := by
      simp only [degree, neighborFinset_sup_of_disjoint w hd, Finset.card_disjUnion]
    have he : Even ((H ⊔ C).degree w) := hdeg ▸
      (hH w).add (even_degree_of_isCycles hp.isCycles_spanningCoe_toSubgraph w)
    convert! he
  -- The first edge of the cycle witnesses strict growth.
  have hadj : C.Adj v p.snd := p.toSubgraph_adj_snd hp.not_nil
  have hlt : H < H ⊔ C := lt_iff_le_not_ge.mpr ⟨le_sup_left, fun hle ↦
    (hC hadj).2 (hle (Or.inr hadj))⟩
  apply (hmax _ hsup).not_gt
  convert! Finset.card_lt_card (edgeFinset_strict_mono hlt)

open scoped Classical in
/-- A forest on `V` has at most `Fintype.card V` edges, including when `V` is empty. -/
theorem card_edgeFinset_le_of_isAcyclic {F : SimpleGraph V} (hF : F.IsAcyclic) :
    F.edgeFinset.card ≤ Fintype.card V := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simpa using F.card_edgeFinset_le_card_choose_two
  · have htop : (⊤ : SimpleGraph V).Connected := connected_top
    obtain ⟨T, hFT, _, hT⟩ := htop.exists_isTree_le_of_le_of_isAcyclic le_top hF
    have hc := hT.card_edgeFinset
    exact (Finset.card_le_card (edgeFinset_mono hFT)).trans (by omega)

open scoped Classical in
/-- A uniform bound on the even subgraphs of `G` extends to `G`, at the cost of at most
one extra piece per vertex. -/
theorem bound_of_even_subgraphs (G : SimpleGraph V) {b : ℕ}
    (heven : ∀ H ≤ G, (∀ v, Even (H.degree v)) → Bound H b) :
    Bound G (b + Fintype.card V) := by
  classical
  obtain ⟨H, hHG, hH, hF⟩ := exists_even_subgraph_acyclic_sdiff G
  have hrem := (trivial_bound (G \ H)).mono (card_edgeFinset_le_of_isAcyclic hF)
  simpa only [sup_sdiff_cancel_right hHG] using
    (heven H hHG hH).sup_of_disjoint hrem disjoint_sdiff_self_right

end Erdos184.Core
