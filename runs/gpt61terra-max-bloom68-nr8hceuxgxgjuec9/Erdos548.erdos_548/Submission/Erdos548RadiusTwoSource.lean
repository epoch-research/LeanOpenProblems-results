import Submission.Erdos548RadiusTwoFlow

/-! Source-type and strict corollaries for radius-at-most-two target trees.
These are restricted-target results and do not assert unrestricted Erdős--Sós. -/
open SimpleGraph Erdos548DegreeFlowReduction Erdos548RadiusTwoFlow Erdos548Analysis
open scoped Classical
namespace Erdos548RadiusTwoSource
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- Strict density implies a copy for every target with a radius-two root. -/
theorem strict_radius_two {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (root : V) (hradius : ∀ v, T.dist root v ≤ 2)
    (hdense : (k-1) * Fintype.card W < 2 * G.edgeFinset.card) :
    T.IsContained G := by
  by_contra hfree
  have hf := radius_two_tree_free_degree_flow T G k hk hcard hT root hradius hfree
  have hb := flow_edge_bound G (k-1) hf
  omega

/-- The exact source inequality for the restricted radius-two target class. -/
theorem source_radius_two (n k : ℕ) (hkn : k+1 ≤ n)
    (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree)
    (root : Fin (k+1)) (hradius : ∀ v, T.dist root v ≤ 2) :
    T.IsContained G := by
  classical
  by_cases hk0 : k = 0
  · subst k
    exact singleton_always_contained n (by omega) G T
  have hk : 1 ≤ k := by omega
  have hcoef : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num
  have hdenseQ : (((k - 1) * n : ℕ) : ℚ) < 2 * G.edgeFinset.card := by
    simp only [Nat.cast_mul, hcoef]
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
    linarith
  have hdense : (k - 1) * n < 2 * G.edgeFinset.card := by exact_mod_cast hdenseQ
  apply strict_radius_two T G k hk (by simp) hT root hradius
  simpa using hdense

#print axioms strict_radius_two
#print axioms source_radius_two
end Erdos548RadiusTwoSource
