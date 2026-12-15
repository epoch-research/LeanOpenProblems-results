import Submission.Erdos548LocalMinHigh
import Submission.Erdos548LeafBundle
import Submission.Erdos548Analysis

/-!
Critical-core consequences of the minimum/high-degree tree theorem. These are
independent of the supplied specification and do not prove its general case.
-/

open SimpleGraph Erdos548CriticalCore Erdos548LeafBundle Erdos548RootedGreedy
open Erdos548LocalMinHigh
open scoped Classical

namespace Erdos548LocalDegreeBounds

set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

/-- A density level that makes a critical core have minimum degree `k-2`
and a vertex of degree at least `k` forces every `k`-edge tree. -/
theorem tree_of_density_level {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 4 ≤ k) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (q : ℕ) (hqhigh : k-1 ≤ q) (hqmin : 2*(k-3) ≤ q)
    (hdense : q * Fintype.card W < 2 * G.edgeFinset.card) : T.IsContained G := by
  classical
  obtain ⟨S, _hSne, hpos, hinc⟩ := graph_has_critical_core G q hdense
  let H : SimpleGraph ↥(S : Set W) := G.induce (S : Set W)
  have hHpos : q * Fintype.card ↥(S : Set W) < 2 * H.edgeFinset.card := by
    rw [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset]
    change q * S.card < 2 * (G.induce (S : Set W)).edgeFinset.card
    rw [← card_filter_edgeFinset_toFinset_subset S]
    exact hpos
  have hHmin : ∀ w : ↥(S : Set W), Fintype.card V-3 ≤ H.degree w := by
    intro w
    have hinc' : ∀ B : Finset W, B ⊆ S → B.Nonempty →
        ((q+1)-1) * B.card < 2 * (incident G.edgeFinset Sym2.toFinset S B).card := by
      simpa using hinc
    have hlo := critical_implies_min_degree G S (q+1) (by omega) hinc' w.val w.property
    have heq := induced_degree_eq_filter G S w
    change H.degree w = _ at heq
    rw [← heq] at hlo
    omega
  have hHposK : (k-1) * Fintype.card ↥(S : Set W) < 2 * H.edgeFinset.card :=
    (Nat.mul_le_mul_right _ hqhigh).trans_lt hHpos
  obtain ⟨image, hhigh⟩ := exists_high_degree_of_dense H k (by omega) hHposK
  have ht : 5 ≤ Fintype.card V := by omega
  have hhigh' : Fintype.card V-1 ≤ H.degree image := by omega
  have hcopy := all_trees_of_min_high T H hT ht hHmin image hhigh'
  exact hcopy.trans ⟨SimpleGraph.Copy.induce G (S : Set W)⟩

/-- An unconditional target-free edge bound for every tree with `k≥4`
edges. For `k≥5` its coefficient is `2(k-3)`. -/
theorem tree_free_edge_bound {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 4 ≤ k) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (hfree : ¬ T.IsContained G) :
    2*G.edgeFinset.card ≤ max (k-1) (2*(k-3)) * Fintype.card W := by
  by_contra hn
  have hdense : max (k-1) (2*(k-3)) * Fintype.card W < 2*G.edgeFinset.card :=
    Nat.lt_of_not_ge hn
  exact hfree (tree_of_density_level T G k hk hcard hT _ (le_max_left _ _)
    (le_max_right _ _) hdense)

/-- The usual strict-density conclusion for all trees with four or five edges. -/
theorem strict_four_five {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 4 ≤ k) (hk5 : k ≤ 5)
    (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (hdense : (k-1)*Fintype.card W < 2*G.edgeFinset.card) : T.IsContained G := by
  apply tree_of_density_level T G k hk hcard hT (k-1) (by omega) (by omega) hdense

/-- The same strict-density conclusion for one, two, or three edges. -/
theorem strict_one_two_three {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (hk3 : k ≤ 3)
    (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (hdense : (k-1)*Fintype.card W < 2*G.edgeFinset.card) : T.IsContained G := by
  classical
  obtain ⟨S, _hSne, hpos, hinc⟩ := graph_has_critical_core G (k-1) hdense
  let H : SimpleGraph ↥(S : Set W) := G.induce (S : Set W)
  have hHpos : (k-1) * Fintype.card ↥(S : Set W) < 2 * H.edgeFinset.card := by
    rw [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset]
    change (k-1)*S.card < 2*(G.induce (S : Set W)).edgeFinset.card
    rw [← card_filter_edgeFinset_toFinset_subset S]
    exact hpos
  have hHmin : ∀ w : ↥(S : Set W), k-1 ≤ H.degree w := by
    intro w
    have hlo := critical_implies_min_degree G S k hk hinc w.val w.property
    have heq := induced_degree_eq_filter G S w
    change H.degree w = _ at heq
    rw [← heq] at hlo
    omega
  have hcopy := dense_min_degree_tree_contained T H k hk hcard hT hHmin hHpos
  exact hcopy.trans ⟨SimpleGraph.Copy.induce G (S : Set W)⟩

/-- The strict Erdős--Sós conclusion for every tree with one through five edges. -/
theorem strict_one_through_five {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (hk5 : k ≤ 5)
    (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (hdense : (k-1)*Fintype.card W < 2*G.edgeFinset.card) : T.IsContained G := by
  by_cases h3 : k ≤ 3
  · exact strict_one_two_three T G k hk h3 hcard hT hdense
  · exact strict_four_five T G k (by omega) hk5 hcard hT hdense

/-- The exact source-style `+1` hypothesis for all `k≤5`, including `k=0`.
No source theorem is imported. -/
theorem source_k_le_five (n k : ℕ) (hk : k+1 ≤ n) (hk5 : k ≤ 5)
    (G : SimpleGraph (Fin n)) (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree)
    (hG : ((k : ℚ)-1)/2*n+1 ≤ (G.edgeSet.ncard : ℚ)) : T.IsContained G := by
  classical
  by_cases hk0 : k = 0
  · subst k
    exact Erdos548Analysis.singleton_always_contained n (by omega) G T
  have hk1 : 1 ≤ k := by omega
  have hc : ((k-1 : ℕ) : ℚ) = (k : ℚ)-1 := by
    rw [Nat.cast_sub hk1]
    norm_num
  have hq : ((k-1 : ℕ) : ℚ)*n < 2*(G.edgeSet.ncard : ℚ) := by
    rw [hc]
    linarith
  have hn : (k-1)*n < 2*G.edgeSet.ncard := by exact_mod_cast hq
  have heq : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
  have hdense : (k-1)*Fintype.card (Fin n) < 2*G.edgeFinset.card := by
    simpa [heq] using hn
  exact strict_one_through_five T G k hk1 hk5 (by simp) hT hdense

/-- Any target-free strict-density host has a vertex of degree at most `k-3`.
For a critical core this improves the earlier `k-2` upper endpoint. -/
theorem counterexample_has_degree_at_most_k_sub_three {V W : Type}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 4 ≤ k) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (hdense : (k-1)*Fintype.card W < 2*G.edgeFinset.card)
    (hfree : ¬ T.IsContained G) : ∃ w : W, G.degree w ≤ k-3 := by
  classical
  by_contra hn
  push Not at hn
  have hmin : ∀ w : W, Fintype.card V-3 ≤ G.degree w := by
    intro w
    have hh := hn w
    omega
  obtain ⟨high,hhigh⟩ := exists_high_degree_of_dense G k (by omega) hdense
  exact hfree (all_trees_of_min_high T G hT (by omega) hmin high (by omega))

/-- The improved degree window in any hypothetical critical counterexample. -/
theorem critical_counterexample_degree_window {V W : Type}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 4 ≤ k) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (hdense : (k-1)*Fintype.card W < 2*G.edgeFinset.card)
    (hinc : ∀ A : Finset W, A.Nonempty →
      (k-1)*A.card < 2*(incident G.edgeFinset Sym2.toFinset Finset.univ A).card)
    (hfree : ¬ T.IsContained G) :
    ∃ w : W, (k+1)/2 ≤ G.degree w ∧ G.degree w ≤ k-3 := by
  classical
  obtain ⟨w,hw⟩ := counterexample_has_degree_at_most_k_sub_three T G k hk hcard hT hdense hfree
  have hi : ∀ A : Finset W, A ⊆ Finset.univ → A.Nonempty →
      (k-1)*A.card < 2*(incident G.edgeFinset Sym2.toFinset Finset.univ A).card := by
    intro A _ hne
    exact hinc A hne
  have hlo := critical_implies_min_degree G Finset.univ k (by omega) hi w (Finset.mem_univ w)
  have heq : (Finset.univ.filter (G.Adj w)).card = G.degree w := by
    rw [← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
  rw [heq] at hlo
  exact ⟨w,hlo,hw⟩

/-- A sparse-complement corollary, including the `n=k+3` regime. -/
theorem strict_of_complement_max_degree_four {V W : Type}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 4 ≤ k) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (horder : k+3 ≤ Fintype.card W) (hcomp : ∀ w, Gᶜ.degree w ≤ 4)
    (hdense : (k-1)*Fintype.card W < 2*G.edgeFinset.card) : T.IsContained G := by
  classical
  have hmin : ∀ w : W, Fintype.card V-3 ≤ G.degree w := by
    intro w
    have hh := hcomp w
    rw [SimpleGraph.degree_compl] at hh
    omega
  obtain ⟨high,hhigh⟩ := exists_high_degree_of_dense G k (by omega) hdense
  exact all_trees_of_min_high T G hT (by omega) hmin high (by omega)

#print axioms tree_of_density_level
#print axioms tree_free_edge_bound
#print axioms strict_four_five
#print axioms strict_one_two_three
#print axioms strict_one_through_five
#print axioms source_k_le_five
#print axioms counterexample_has_degree_at_most_k_sub_three
#print axioms critical_counterexample_degree_window
#print axioms strict_of_complement_max_degree_four

end Erdos548LocalDegreeBounds
