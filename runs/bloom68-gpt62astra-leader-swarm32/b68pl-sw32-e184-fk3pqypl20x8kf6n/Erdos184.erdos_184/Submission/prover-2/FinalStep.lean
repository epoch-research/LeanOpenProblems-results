import Submission.SparseState

/-! # Concluding the Erdős--Gallai decomposition from the dense-state reduction -/

namespace Erdos184.FinalStep

open SimpleGraph Filter Erdos184.Partition Erdos184.SizeRecursion
open scoped Classical

private theorem enlarge {X : Type*} {size : X → ℕ} {cost : X → ℝ} {x : X}
    {a b : ℝ} (h : Step size cost a x) (hab : a ≤ b) : Step size cost b x := by
  rcases h with ⟨y,hy,hd⟩ | ⟨s,ys,hsize,hsum,hcost⟩
  · refine Or.inl ⟨y,hy,hd.trans ?_⟩
    have hdif : 0 ≤ (size x : ℝ) - size y := sub_nonneg.mpr (by exact_mod_cast hy.le)
    exact add_le_add_right (mul_le_mul_of_nonneg_right hab hdif) _
  · refine Or.inr ⟨s,ys,hsize,hsum.trans ?_,hcost.trans ?_⟩ <;> gcongr

universe u
/-- Its only hypothesis is the (concrete) dense-graph branch, in the exact
shape exported by `DenseState.denseFromRemoval`. -/
theorem proof_of_dense
    (dense : ∃ a : ℝ, ∃ N : ℕ, ∀ S : GraphState.{u}, N ≤ S.order →
      S.order^2 < S.graph.edgeFinset.card * (Nat.log 2 S.order+1)^16 →
      Step GraphState.order (fun R ↦ (best R.graph : ℝ)) a S) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n:ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, Good H.coe) ∧
        IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  classical
  obtain ⟨a,N,hd⟩ := dense
  let c : ℝ := max 144 a
  have hc : (144:ℝ) ≤ c := le_max_left _ _
  have hca : a ≤ c := le_max_right _ _
  refine graph_theorem (fun {_} _ H ↦ Good H) (fun S ↦ best S.graph)
    (fun S ↦ costLE_best S.graph) (max N 32) 1 c (by norm_num) (by linarith) ?_ ?_
  · intro S
    simp only [one_mul]
    exact_mod_cast (best_le_edges S.graph).trans (SimpleGraph.card_edgeFinset_le_card_choose_two.trans
      (Nat.choose_le_pow (Fintype.card S.V) 2))
  · intro S hN
    by_cases h : S.graph.edgeFinset.card * (Nat.log 2 S.order+1)^16 ≤ S.order^2
    · exact SparseAssembly.sparse_step S hc ((le_max_right N 32).trans hN) h
    · exact enlarge (hd S ((le_max_left N 32).trans hN) (lt_of_not_ge h)) hca

end Erdos184.FinalStep
