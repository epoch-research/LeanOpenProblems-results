import Submission.Local

/-! # Bounded certificates for failure of a global edge cut -/

namespace Erdos74Aux

open SimpleGraph

/-- A node uses at most `l` vertices and branches on all unordered pairs of those vertices. -/
def certBudget : ℕ → ℕ → ℕ
  | 0, l => l
  | k + 1, l => l + (l + 1).choose 2 * certBudget k l

variable {V : Type*}

private lemma bad_root {G : SimpleGraph V} {k l : ℕ}
    (hn : ¬ ∃ T : Finset (Sym2 V), T.card ≤ k ∧ SmallBip (G.deleteEdges (T : Set _)) l) :
    ∃ X : Finset V, X.card ≤ l ∧ ¬ BipOn G (X : Set V) := by
  by_contra! h
  exact hn ⟨∅, by simp, by simpa only [Finset.coe_empty, deleteEdges_empty, SmallBip] using h⟩

/-- A cut that repairs a bad set must contain a pair internal to that set. -/
private lemma cut_hits_root {G : SimpleGraph V} {X : Finset V} {T : Finset (Sym2 V)}
    (hbad : ¬ BipOn G (X : Set V)) (hcut : BipOn (G.deleteEdges (T : Set _)) (X : Set V)) :
    ∃ e ∈ X.sym2, e ∈ T := by
  by_contra hn
  obtain ⟨c, hc⟩ := hcut
  apply hbad
  refine ⟨c, ?_⟩
  intro x y hx hy hxy
  apply hc hx hy
  exact deleteEdges_adj.mpr ⟨hxy, fun he ↦ hn ⟨_, Finset.mk_mem_sym2_iff.mpr ⟨hx, hy⟩, he⟩⟩

private lemma delete_one_then_delete [DecidableEq (Sym2 V)] (G : SimpleGraph V)
    (e : Sym2 V) (T : Finset (Sym2 V)) :
    (G.deleteEdges {e}).deleteEdges (T : Set _) = G.deleteEdges (↑(insert e T) : Set _) := by
  rw [deleteEdges_deleteEdges, Set.singleton_union, Finset.coe_insert]

/-- If no single cut works on all the small sets, a bounded vertex set defeats every cut. -/
private theorem exists_certificate (G : SimpleGraph V) (k l : ℕ)
    (hn : ¬ ∃ T : Finset (Sym2 V), T.card ≤ k ∧ SmallBip (G.deleteEdges (T : Set _)) l) :
    ∃ U : Finset V, U.card ≤ certBudget k l ∧ ∀ T : Finset (Sym2 V), T.card ≤ k →
      ¬ BipOn (G.deleteEdges (T : Set _)) (U : Set V) := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨X, hX, hbad⟩ := bad_root hn
    refine ⟨X, hX, ?_⟩
    intro T hT
    have hEmpty : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hT)
    simpa only [hEmpty, Finset.coe_empty, deleteEdges_empty] using hbad
  | succ k ih =>
    obtain ⟨X, hX, hbad⟩ := bad_root hn
    -- Pre-deleting any one pair leaves a graph with no global cut of size at most `k`.
    have branch (e : Sym2 V) :
        ∃ Y : Finset V, Y.card ≤ certBudget k l ∧ ∀ T : Finset (Sym2 V), T.card ≤ k →
          ¬ BipOn ((G.deleteEdges {e}).deleteEdges (T : Set _)) (Y : Set V) := by
      apply ih (G.deleteEdges {e})
      rintro ⟨T, hT, hgood⟩
      apply hn
      refine ⟨insert e T, (Finset.card_insert_le e T).trans (Nat.succ_le_succ hT), ?_⟩
      rwa [delete_one_then_delete] at hgood
    choose Y hY hYbad using branch
    let U := X ∪ X.sym2.biUnion Y
    refine ⟨U, ?_, ?_⟩
    · have hcount : X.sym2.card ≤ (l + 1).choose 2 := by
        rw [Finset.card_sym2]
        exact Nat.choose_le_choose 2 (Nat.succ_le_succ hX)
      calc
        U.card ≤ X.card + (X.sym2.biUnion Y).card := Finset.card_union_le _ _
        _ ≤ l + X.sym2.card * certBudget k l := Nat.add_le_add hX
          (Finset.card_biUnion_le_card_mul _ _ _ fun e _ ↦ hY e)
        _ ≤ certBudget (k + 1) l := Nat.add_le_add_left (Nat.mul_le_mul_right _ hcount) _
    · intro T hT hgood
      obtain ⟨e, heX, heT⟩ := cut_hits_root hbad
        (hgood.mono (Finset.coe_subset.mpr Finset.subset_union_left))
      -- Follow the branch indexed by `e` and spend just the remaining deletions there.
      apply hYbad e (T.erase e) (by rw [Finset.card_erase_of_mem heT]; omega)
      rw [delete_one_then_delete, Finset.insert_erase heT]
      exact hgood.mono (Finset.coe_subset.mpr
        ((Finset.subset_biUnion_of_mem Y heX).trans Finset.subset_union_right))

/-- A cut for each bounded test set guarantees a single cut working on every `l`-small set. -/
theorem global_cut_of_local {V : Type*} (G : SimpleGraph V) (k l : ℕ)
    (h : ∀ X : Finset V, X.card ≤ certBudget k l → ∃ T : Finset (Sym2 V),
      T.card ≤ k ∧ BipOn (G.deleteEdges (T : Set _)) (X : Set V)) :
    ∃ T : Finset (Sym2 V), T.card ≤ k ∧ SmallBip (G.deleteEdges (T : Set _)) l := by
  by_contra hn
  obtain ⟨U, hU, hbad⟩ := exists_certificate G k l hn
  obtain ⟨T, hT, hgood⟩ := h U hU
  exact hbad T hT hgood

end Erdos74Aux
