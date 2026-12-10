import Submission.DecompositionGlue

/-! # Finite exact paid decompositions

The only allowed paid objects are connected 2-regular subgraphs (simple
cycles) and individual edges. All accounting is by exact edge decomposition.
-/

set_option maxHeartbeats 1000000

namespace OnlinePairing

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- A paid piece is a genuine cycle or a single edge. -/
def GoodPiece {G : SimpleGraph V} (K : G.Subgraph) : Prop :=
  (K.coe.Connected ∧ K.coe.IsRegularOfDegree 2) ∨ K.coe.edgeFinset.card = 1

lemma GoodPiece.liftLE {G H : SimpleGraph V} {K : G.Subgraph}
    (h : G ≤ H) (hK : GoodPiece K) : GoodPiece (K.liftLE h) := by
  classical
  rcases hK with hc | he
  · left
    refine ⟨hc.1, ?_⟩
    intro u
    have hu := hc.2 ⟨u.val, u.property⟩
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard] at hu ⊢
    exact hu
  · right
    rw [SimpleGraph.coe_edgeFinset_card_eq_ncard] at he ⊢
    exact he

/-- A finite exact decomposition within a given budget. -/
def Paid (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ K ∈ D, GoodPiece K) ∧ G.IsDecomposition D ∧ D.card ≤ b

namespace Paid

variable {G H K : SimpleGraph V} {b d : ℕ}

lemma mono (h : Paid G b) (hbd : b ≤ d) : Paid G d := by
  obtain ⟨D, hp, hd, hc⟩ := h
  exact ⟨D, hp, hd, hc.trans hbd⟩

lemma empty : Paid (⊥ : SimpleGraph V) 0 := by
  refine ⟨∅, by simp, ?_, by simp⟩
  constructor <;> simp

lemma singleton_edges (G : SimpleGraph V) : Paid G G.edgeFinset.card := by
  obtain ⟨D, hp, hd, hc⟩ := G.exists_singleton_edge_decomposition
  exact ⟨D, fun K hK => Or.inr (hp K hK), hd, hc.le⟩

lemma union (hH : Paid H b) (hK : Paid K d) (hd : Disjoint H K) :
    Paid (H ⊔ K) (b + d) := by
  classical
  obtain ⟨D, hpD, hdD, hcD⟩ := hH
  obtain ⟨E, hpE, hdE, hcE⟩ := hK
  let h₁ : H ≤ H ⊔ K := le_sup_left
  let h₂ : K ≤ H ⊔ K := le_sup_right
  refine ⟨D.image (Subgraph.liftLE h₁) ∪ E.image (Subgraph.liftLE h₂),
    ?_, isDecomposition_liftLE_union h₁ h₂ hd rfl hdD hdE, ?_⟩
  · intro L hL
    rcases Finset.mem_union.mp hL with hL | hL
    · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hL
      exact (hpD J hJ).liftLE h₁
    · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hL
      exact (hpE J hJ).liftLE h₂
  · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add
      Finset.card_image_le Finset.card_image_le).trans (Nat.add_le_add hcD hcE))

/-- A cycle whose spanning graph is the whole graph is one paid piece. -/
lemma of_cycle (C : G.Subgraph)
    (hC : C.coe.Connected ∧ C.coe.IsRegularOfDegree 2) (hspan : C.spanningCoe = G) :
    Paid G 1 := by
  refine ⟨{C}, ?_, ?_, by simp⟩
  · intro K hK
    obtain rfl := Finset.mem_singleton.mp hK
    exact Or.inl hC
  · constructor
    · intro K hK L hL hne
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hK hL
      exact (hne (hK.trans hL.symm)).elim
    · simpa only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Subgraph.edgeSet_spanningCoe] using
        congrArg SimpleGraph.edgeSet hspan

/-- Finite unions of pairwise edge-disjoint paid graphs add their budgets. -/
lemma finset_sup {I : Type*} (s : Finset I) (F : I → SimpleGraph V) (b : I → ℕ)
    (hp : ∀ i ∈ s, Paid (F i) (b i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (F i) (F j)) :
    Paid (s.sup F) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (empty (V := V))
  | @insert i s hi ih =>
    have hs : Paid (s.sup F) (∑ j ∈ s, b j) := ih
      (fun j hj => hp j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk hjk => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk)
    have hd' : Disjoint (F i) (s.sup F) := by
      rw [Finset.disjoint_sup_right]
      intro j hj
      exact hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (by intro h; exact hi (h ▸ hj))
    simpa [Finset.sup_insert, Finset.sum_insert hi] using
      (hp i (Finset.mem_insert_self _ _)).union hs hd'

end Paid

end OnlinePairing
