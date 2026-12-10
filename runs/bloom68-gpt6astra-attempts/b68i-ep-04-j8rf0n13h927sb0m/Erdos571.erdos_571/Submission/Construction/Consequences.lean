import Submission.Construction.PowerTransfer
import Submission.Construction.Balance

/-! # Convenient public adjacency and closure APIs for the two-anchor constructions -/

open SimpleGraph

namespace Erdos571Proof

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {c : G.Coloring (Fin 2)}
    {R : Finset V} {m : ℕ}

/-- Consecutive vertices on each private `Bm` replacement path are adjacent. -/
theorem Bm_path_adj (e : OrientedEdge G c) (i : Fin ((m - 1) + 1)) :
    (Bm G c m).Adj (pathVertex e i.castSucc) (pathVertex e i.succ) :=
  anchoredGraph_path_adj _ _ e i

/-- The anchor of each old colour is adjacent to every old vertex in that colour. -/
theorem Bm_spoke_adj (v : V) : (Bm G c m).Adj (oldVertex v) (anchorVertex (c v)) :=
  anchoredGraph_spoke_adj _ _ ⟨v, Finset.mem_univ _⟩

/-- Consecutive vertices on each private `Am` replacement path are adjacent. -/
theorem Am_path_adj (e : OrientedEdge G c) (i : Fin ((m - 1) + 1)) :
    (Am G c R m).Adj (pathVertex e i.castSucc) (pathVertex e i.succ) :=
  anchoredGraph_path_adj _ _ e i

/-- The retained anchor in an old nonroot's colour is adjacent to that nonroot. -/
theorem Am_spoke_adj (v : V) (hv : v ∉ R) :
    (Am G c R m).Adj (oldVertex v) (anchorVertex (⟨c v, v, hv, rfl⟩ : ActiveAnchor c R)) :=
  anchoredGraph_spoke_adj _ _ ⟨v, (mem_oldNonroots R v).mpr hv⟩

/-- Exhaustive adjacency description of `Bm`: a consecutive path pair or an anchor spoke,
with either orientation. This is useful for constructing ordinary embeddings out of `Bm`. -/
theorem Bm_adj_iff (x y : BmVertex G c m) :
    (Bm G c m).Adj x y ↔
      (∃ e : OrientedEdge G c, ∃ i : Fin ((m - 1) + 1),
        (pathVertex e i.castSucc = x ∧ pathVertex e i.succ = y) ∨
        (pathVertex e i.castSucc = y ∧ pathVertex e i.succ = x)) ∨
      (∃ v : V, (oldVertex v = x ∧ anchorVertex (c v) = y) ∨
        (oldVertex v = y ∧ anchorVertex (c v) = x)) := by
  rw [Bm, anchoredGraph, presentedGraph_adj_iff _ _ (anchored_endpoints_ne _ _)]
  constructor
  · rintro ⟨(⟨e, i⟩ | v), h⟩
    · exact Or.inl ⟨e, i, h⟩
    · exact Or.inr ⟨v, h⟩
  · rintro (⟨e, i, h⟩ | ⟨v, h⟩)
    · exact ⟨Sum.inl (e, i), h⟩
    · exact ⟨Sum.inr ⟨v, Finset.mem_univ _⟩, h⟩

/-- Exhaustive adjacency description of `Am`; only old nonroots have anchor spokes. -/
theorem Am_adj_iff (x y : AmVertex G c R m) :
    (Am G c R m).Adj x y ↔
      (∃ e : OrientedEdge G c, ∃ i : Fin ((m - 1) + 1),
        (pathVertex e i.castSucc = x ∧ pathVertex e i.succ = y) ∨
        (pathVertex e i.castSucc = y ∧ pathVertex e i.succ = x)) ∨
      (∃ v : {v // v ∈ oldNonroots R},
        (oldVertex v.val = x ∧ anchorVertex (nonrootAnchor c R v) = y) ∨
        (oldVertex v.val = y ∧ anchorVertex (nonrootAnchor c R v) = x)) := by
  rw [Am, anchoredGraph, presentedGraph_adj_iff _ _ (anchored_endpoints_ne _ _)]
  constructor
  · rintro ⟨(⟨e, i⟩ | v), h⟩
    · exact Or.inl ⟨e, i, h⟩
    · exact Or.inr ⟨v, h⟩
  · rintro (⟨e, i, h⟩ | ⟨v, h⟩)
    · exact ⟨Sum.inl (e, i), h⟩
    · exact ⟨Sum.inr v, h⟩

/-- The root count is the number of old roots plus the number of nonempty old nonroot colours. -/
theorem Am_rootCount (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (R : Finset V) (m : ℕ) :
    (AmRoots G c R m).card = R.card + Fintype.card (ActiveAnchor c R) :=
  anchoredRoots_card R

/-- The output edge surplus over nonroots is exactly the old edge count. -/
theorem Am_edge_nonroot_identity (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (R : Finset V) (m : ℕ) :
    (Am G c R m).edgeSet.ncard =
      (Fintype.card (AmVertex G c R m) - (AmRoots G c R m).card) + G.edgeSet.ncard := by
  rw [Am_nonrootCount, Am, anchoredGraph_edgeCount, card_oldNonroots]
  ring

/-- Positive nonroot count is preserved. -/
theorem Am_nonroot_pos (ha : 0 < Fintype.card V - R.card) (m : ℕ) :
    0 < Fintype.card (AmVertex G c R m) - (AmRoots G c R m).card := by
  rw [Am_nonrootCount]
  omega

/-- The output has at least as many edges as nonroots, without any input density assumption. -/
theorem Am_edges_ge_nonroots (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (R : Finset V) (m : ℕ) :
    Fintype.card (AmVertex G c R m) - (AmRoots G c R m).card ≤ (Am G c R m).edgeSet.ncard := by
  rw [Am_edge_nonroot_identity]
  exact Nat.le_add_right _ _

/-- Independent, nonempty roots and connectedness pass through the entire rooted operation. -/
theorem Am_rooted_closure (hG : G.Connected) (hR : R.Nonempty)
    (hI : G.IsIndepSet (R : Set V)) (hbal : RootBalanced G R)
    (ha : 0 < Fintype.card V - R.card) (m : ℕ) :
    (Am G c R m).Connected ∧ (Am G c R m).IsBipartite ∧
      (AmRoots G c R m).Nonempty ∧ (Am G c R m).IsIndepSet (AmRoots G c R m : Set _) ∧
      RootBalanced (Am G c R m) (AmRoots G c R m) ∧
      0 < Fintype.card (AmVertex G c R m) - (AmRoots G c R m).card ∧
      Fintype.card (AmVertex G c R m) - (AmRoots G c R m).card ≤ (Am G c R m).edgeSet.ncard :=
  ⟨Am_connected hG R m, Am_isBipartite G c R m, Am_roots_nonempty hR m,
    Am_roots_independent hI m, Am_rootBalanced hbal m, Am_nonroot_pos ha m,
    Am_edges_ge_nonroots G c R m⟩

end Erdos571Proof
