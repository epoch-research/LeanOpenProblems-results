import Mathlib

/-! Standalone parity-correction lemma for the reduction of Erdős #184 to even graphs.
No conjecture or Submission file is imported. Removing the edges of an arbitrary spanning
forest is not correct: choose a maximal even subgraph, and the complement is a forest. -/
namespace Erdos184Literature
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]

/-- Even here means all degrees even; isolates and multiple components are allowed. -/
def EvenDegrees (G : SimpleGraph V) : Prop := ∀ v, Even (G.degree v)

private theorem even_of_isCycles {J : SimpleGraph V} (hJ : J.IsCycles) : EvenDegrees J := by
  intro v
  by_cases hv : (J.neighborSet v).Nonempty
  · have heq : J.degree v = 2 := by
      rw [← J.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
      exact hJ hv
    simp [heq]
  · have heq := Nat.eq_zero_of_not_pos (degree_pos_iff_nonempty.not.mpr hv)
    simp [heq]

private theorem even_sup {H J : SimpleGraph V} (hd : Disjoint H J)
    (hH : EvenDegrees H) (hJ : EvenDegrees J) : EvenDegrees (H ⊔ J) := by
  intro v
  have heH := hH v
  have heJ := hJ v
  simp only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] at heH heJ ⊢
  rw [neighborSet_sup, Set.ncard_union_eq (disjoint_neighborSet.mpr hd v)]
  exact heH.add heJ

/-- The number of edges of any forest on `n` vertices is at most `n - 1` (Nat subtraction). -/
theorem forest_edge_bound {F : SimpleGraph V} (hF : F.IsAcyclic) :
    F.edgeFinset.card ≤ Fintype.card V - 1 := by
  cases isEmpty_or_nonempty V with
  | inl h =>
    have hbot : F = ⊥ := Subsingleton.elim ..
    simp [hbot]
  | inr h =>
    have hc : (⊤ : SimpleGraph V).Connected := connected_top
    obtain ⟨T, hFT, _, ht⟩ := hc.exists_isTree_le_of_le_of_isAcyclic le_top hF
    have hf := Finset.card_mono (edgeFinset_mono hFT)
    have hcard := ht.card_edgeFinset
    omega

/-- Every finite simple graph has an even spanning subgraph whose complement in the graph
is a forest of at most `n - 1` edges. This by itself gives *no* linear bound on the number
of cycles needed to partition the even subgraph. -/
theorem parity_forest (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ EvenDegrees H ∧ (G \ H).IsAcyclic ∧
      (G \ H).edgeFinset.card ≤ Fintype.card V - 1 := by
  let S : Set (SimpleGraph V) := {H | H ≤ G ∧ EvenDegrees H}
  have hbot : (⊥ : SimpleGraph V) ∈ S := ⟨bot_le, by intro v; simp⟩
  obtain ⟨H, hH⟩ := S.toFinite.exists_maximal ⟨⊥, hbot⟩
  have hHG : H ≤ G := hH.prop.1
  have hE : EvenDegrees H := hH.prop.2
  have hac : (G \ H).IsAcyclic := by
    intro v p hp
    let J := p.toSubgraph.spanningCoe
    have hJ : J ≤ G \ H := p.toSubgraph.spanningCoe_le
    have hd : Disjoint H J := disjoint_sdiff_self_right.mono_right hJ
    have hplus : H ⊔ J ∈ S := ⟨sup_le hHG (hJ.trans sdiff_le),
      even_sup hd hE (even_of_isCycles hp.isCycles_spanningCoe_toSubgraph)⟩
    have hjbot : J = ⊥ := hd.eq_bot_of_ge (le_sup_right.trans (hH.le_of_ge hplus le_sup_left))
    have hne : J ≠ ⊥ := ne_bot_iff_exists_adj.mpr ⟨v, p.snd, p.toSubgraph_adj_snd hp.not_nil⟩
    exact hne hjbot
  refine ⟨H, hHG, hE, hac, ?_⟩
  simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using forest_edge_bound hac

#print axioms parity_forest
end Erdos184Literature
