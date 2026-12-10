import Submission.Annuli
import Submission.Transversals

/-!
# A divergent bound incompatible with infinite chromatic number

We choose a sufficiently slow integer-valued function by taking the inverse of
cumulative finite-certificate bounds. Its precise growth rate is not needed.
A graph whose finite subgraphs obey this bound is four-colorable.
-/

namespace Erdos74SlowBound

open Filter SimpleGraph

/-- The number of vertices needed for a transversal certificate at scale `i`. -/
def threshold (i : ℕ) : ℕ :=
  2 * Erdos74Hitting.bound (Erdos74Annuli.cutoff i) i

/-- An increasing, unbounded majorant of the certificate thresholds. -/
def cumulative (i : ℕ) : ℕ :=
  i + ∑ j ∈ Finset.range (i + 1), threshold j

lemma self_le_cumulative (i : ℕ) : i ≤ cumulative i := by
  unfold cumulative
  omega

lemma threshold_le_cumulative (i : ℕ) : threshold i ≤ cumulative i := by
  unfold cumulative
  rw [Finset.sum_range_succ]
  omega

lemma cumulative_monotone : Monotone cumulative := by
  apply monotone_nat_of_le_succ
  intro i
  unfold cumulative
  rw [Finset.sum_range_succ threshold (i + 1)]
  omega

private lemma exists_cumulative_ge (n : ℕ) : ∃ i, n ≤ cumulative i :=
  ⟨n, self_le_cumulative n⟩

/-- A slowly diverging budget, equal to the first scale whose cumulative
certificate bound reaches the prescribed number of vertices. -/
noncomputable def budget (n : ℕ) : ℕ :=
  Nat.find (exists_cumulative_ge n)

lemma le_cumulative_budget (n : ℕ) : n ≤ cumulative (budget n) :=
  Nat.find_spec (exists_cumulative_ge n)

lemma budget_le_of_le_threshold {n i : ℕ} (hn : n ≤ threshold i) :
    budget n ≤ i :=
  Nat.find_min' (exists_cumulative_ge n) (hn.trans (threshold_le_cumulative i))

lemma budget_tendsto : Tendsto budget atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨cumulative b + 1, ?_⟩
  intro n hn
  by_contra! h
  have hc := (le_cumulative_budget n).trans (cumulative_monotone h.le)
  omega

/-- The counterexample budget forces a finite coloring. This uses only
finite subgraph bipartizations, even when the ambient graph is infinite. -/
theorem colorable_four_of_hereditary_bound {V : Type*} (G : SimpleGraph V)
    (h : ∀ A : G.Subgraph, A.verts.Finite →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.ncard ≤ budget A.verts.ncard ∧
        (A.deleteEdges E).coe.IsBipartite) :
    G.Colorable 4 := by
  apply Erdos74Annuli.colorable_four_of_small_short_odd_walk_transversals
  intro i
  apply Erdos74Transversals.exists_transversal_of_local G (Erdos74Annuli.cutoff i) i
  intro A hA hn
  obtain ⟨E, hE, hcard, hb⟩ := h A hA
  exact ⟨E, hE, hcard.trans (budget_le_of_le_threshold hn), hb⟩

end Erdos74SlowBound
