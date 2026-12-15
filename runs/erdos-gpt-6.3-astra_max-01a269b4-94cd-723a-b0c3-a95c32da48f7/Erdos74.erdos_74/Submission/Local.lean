import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Contrapose

/-!
# A bounded witness for failure of a common deletion

If no single set of `k` edges makes all sets of size at most `r` bipartite,
choose a non-bipartite set of size at most `r`. Any successful deletion must
hit a pair within that set. Branching on the pair to delete and repeating this
argument builds a finite obstruction, with size bounded by `witnessSize r k`.
-/

open SimpleGraph

namespace Erdos74

variable {V : Type*}

def BiOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ c : V → Fin 2, ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → G.Adj x y → c x ≠ c y

def LocallyBip (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ r → BiOn G S

def witnessSize (r : ℕ) : ℕ → ℕ
  | 0 => r
  | k + 1 => r + r * r * witnessSize r k

/-- Individual deletion bounds on larger sets yield a common deletion on smaller sets. -/
theorem common_deletion {G : SimpleGraph V} {r k : ℕ}
    (h : ∀ S : Finset V, S.card ≤ witnessSize r k →
      ∃ D : Finset (Sym2 V), D.card ≤ k ∧ BiOn (G.deleteEdges (D : Set (Sym2 V))) S) :
    ∃ D : Finset (Sym2 V), D.card ≤ k ∧ LocallyBip (G.deleteEdges (D : Set (Sym2 V))) r := by
  classical
  contrapose! h with hfail
  induction k generalizing G
  all_goals
    -- In particular, deleting nothing leaves a small non-bipartite set S.
    have h₀ := hfail ∅ (by simp)
    rw [Finset.coe_empty, deleteEdges_empty, LocallyBip] at h₀
    push Not at h₀
    obtain ⟨S, hS, hnS⟩ := h₀
  case zero =>
    refine ⟨S, hS, ?_⟩
    intro D hD
    have hempty : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
    rwa [hempty, Finset.coe_empty, deleteEdges_empty]
  case succ k ih =>
    -- After any first deletion, k further deletions still cannot suffice.
    have hstep (e : Sym2 V) (D : Finset (Sym2 V)) (hD : D.card ≤ k) :
        ¬ LocallyBip ((G.deleteEdges {e}).deleteEdges (D : Set (Sym2 V))) r := by
      rw [deleteEdges_deleteEdges, Set.singleton_union, ← Finset.coe_insert]
      exact hfail _ ((Finset.card_insert_le e D).trans (Nat.succ_le_succ hD))
    choose W hW hnW using fun p : V × V => ih (hstep s(p.1, p.2))
    refine ⟨S ∪ (S ×ˢ S).biUnion W, ?_, ?_⟩
    · rw [witnessSize]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add hS ?_)
      refine (Finset.card_biUnion_le_card_mul _ W _ (fun p _ => hW p)).trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hS hS)
    rintro D hD ⟨c, hc⟩
    -- Unless D hits a pair in S, its coloring also works on S in the original graph.
    have hhit : ∃ x ∈ S, ∃ y ∈ S, s(x, y) ∈ D := by
      by_contra! hmiss
      apply hnS
      refine ⟨c, ?_⟩
      intro x y hx hy hxy
      exact hc (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy)
        (deleteEdges_adj.mpr ⟨hxy, hmiss x hx y hy⟩)
    obtain ⟨x, hx, y, hy, he⟩ := hhit
    -- Restrict the coloring to the witness for this first deletion.
    apply hnW (x, y) (D.erase s(x, y))
    · exact Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem he).trans_le hD)
    rw [deleteEdges_deleteEdges, Set.singleton_union, ← Finset.coe_insert, Finset.insert_erase he]
    have hsub : W (x, y) ⊆ S ∪ (S ×ˢ S).biUnion W :=
      (Finset.subset_biUnion_of_mem W (Finset.mk_mem_product hx hy)).trans Finset.subset_union_right
    exact ⟨c, fun {_ _} hu hv => hc (hsub hu) (hsub hv)⟩

end Erdos74
