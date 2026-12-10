import Submission.CommonNeighborTarget

/-!
# Applicability of the explicit leaf-core target

This file verifies that the concrete target really is a tree with precisely
the declared leaf roots. It also identifies any graph supplied on these role
types with the concrete target from its root/core adjacency data. These are
structural equalities, not hypotheses asserting an embedding into the host.
-/

noncomputable section
open scoped Classical

namespace Erdos571.CommonNeighbor.LeafCore
open SimpleGraph

variable {A B R : Type*} {m : ℕ} (P : LeafCore A B R m)

/-- All and only the declared original root leaves are attached. -/
lemma root_leaf (r : R ⊕ Fin m) :
    StationaryTree.Leaf P.target (.inl r) (.inr (P.parent r)) := by
  rintro (s | u)
  · simp [target]
  · simp [target]

/-- The nonroot core is an actual induced subgraph of the target. -/
def coreEmbedding : P.core ↪g P.target where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := Iff.rfl

lemma target_connected : P.target.Connected := by
  let : Nonempty (A ⊕ B) := P.tree.connected.nonempty
  have hc (u w : A ⊕ B) : P.target.Reachable (.inr u) (.inr w) :=
    (P.tree.connected.preconnected u w).map P.coreEmbedding.toHom
  have hr (r : R ⊕ Fin m) : P.target.Adj (.inl r) (.inr (P.parent r)) := rfl
  refine ⟨?_⟩
  rintro (r | u) (s | w)
  · exact (hr r).reachable.trans ((hc _ _).trans (hr s).symm.reachable)
  · exact (hr r).reachable.trans (hc _ _)
  · exact (hc _ _).trans (hr s).symm.reachable
  · exact hc _ _

/-- A target edge is either one original root edge or one core edge. In
particular a missing private root contributes no edge or vertex. -/
def targetEdgeEquiv : P.target.edgeSet ≃ (R ⊕ Fin m) ⊕ P.core.edgeSet where
  toFun := fun ⟨e, he⟩ =>
    e.fromRelNdrec (sym := P.target.symm) he (fun
      | .inl _, .inl _, h => False.elim h
      | .inl r, .inr _, _ => .inl r
      | .inr _, .inl r, _ => .inl r
      | .inr u, .inr w, h => .inr ⟨s(u,w), h⟩) (by
        rintro (r | u) (s | w) h
        · exact h.elim
        · rfl
        · rfl
        · exact congrArg Sum.inr (Subtype.ext Sym2.eq_swap))
  invFun
    | .inl r => ⟨s(.inl r, .inr (P.parent r)), rfl⟩
    | .inr e => P.coreEmbedding.mapEdgeSet e
  left_inv := by
    rintro ⟨⟨r | u, s | w⟩, h⟩
    · exact h.elim
    · change w = P.parent r at h
      subst w
      rfl
    · change u = P.parent s at h
      subst u
      exact Subtype.ext Sym2.eq_swap
    · rfl
  right_inv := by
    rintro (r | ⟨⟨u,w⟩, h⟩)
    · rfl
    · rfl

/-- Thus these data describe an ordinary finite leaf-rooted TREE, not merely
an auxiliary superpattern. No balancedness hypothesis is needed for pruning. -/
theorem target_isTree [Fintype A] [Fintype B] [Fintype R] : P.target.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨P.target_connected, ?_⟩
  rw [Nat.card_congr P.targetEdgeEquiv, Nat.card_sum, Nat.card_sum]
  have hc := (SimpleGraph.isTree_iff_connected_and_card.mp P.tree).2
  simp only [Nat.card_sum] at hc ⊢
  omega

/-- Arbitrary graphs on the explicit role types are accepted by their exact
leaf-root/core structure. The target used in the freeness hypothesis is the
same graph, not another graph whose power is assumed absent. -/
theorem eq_target_of_structure (T : SimpleGraph ((R ⊕ Fin m) ⊕ (A ⊕ B)))
    (hr : RootedGraph.RootsIndependent T)
    (hl : ∀ r u, T.Adj (.inl r) (.inr u) ↔ u = P.parent r)
    (hc : ∀ u w, T.Adj (.inr u) (.inr w) ↔ P.core.Adj u w) : T = P.target := by
  ext x y
  cases x with
  | inl r =>
    cases y with
    | inl s => exact iff_of_false (hr r s) not_false
    | inr w => exact hl r w
  | inr u =>
    cases y with
    | inl s =>
      change T.Adj (.inr u) (.inl s) ↔ u = P.parent s
      rw [T.adj_comm]
      exact hl s u
    | inr w => exact hc u w

end Erdos571.CommonNeighbor.LeafCore
