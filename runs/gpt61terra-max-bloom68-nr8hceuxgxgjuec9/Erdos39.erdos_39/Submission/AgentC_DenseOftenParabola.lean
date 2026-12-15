import Submission.AgentC_FiniteParabola

/-!
An unconditional dense-often infinite Sidon set, using the finite quadratic
residue construction in `AgentC_FiniteParabola` and the block-pasting argument
in `AgentC_DenseOften`. No result from `Submission.Spec` is used.
-/

open Filter Asymptotics

namespace AgentC

/-- An infinite Sidon subset of the positive integers has square-root density
at an unbounded sequence of scales (constant `1 / sqrt 80`). -/
theorem unconditional_sidon_dense_often :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      ∀ K : ℕ, ∃ N ≥ K, N ≤ 80 * (((Set.Icc 1 N) ∩ A).ncard) ^ 2 := by
  simpa only [tally] using infinite_sidon_dense_often quadraticSidonBlocks

/-- A counterexample to replacing the all-scales condition by dense scales:
its counting function is not even bounded below by any multiple of `N^(1/3)`
at every sufficiently large `N`. -/
theorem dense_often_but_not_cube_root :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      (∀ K : ℕ, ∃ N ≥ K, N ≤ 80 * (((Set.Icc 1 N) ∩ A).ncard) ^ 2) ∧
      ¬ ((· ^ ((1 : ℝ) / 2 - 1 / 6) : ℕ → ℝ) =O[atTop]
        fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) := by
  simpa only [powerBound, tally] using dense_often_not_near_half quadraticSidonBlocks

/-- The dense and sparse scales can be quantified simultaneously for one
Sidon set of positive integers. -/
theorem dense_often_and_deep_gaps :
    ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧ A.Infinite ∧ IsSidon A ∧
      (∀ K : ℕ, ∃ N ≥ K, N ≤ 80 * (((Set.Icc 1 N) ∩ A).ncard) ^ 2) ∧
      (∀ C K : ℕ, ∃ N ≥ K, C * (((Set.Icc 1 N) ∩ A).ncard) ^ 3 < N) := by
  refine ⟨denseUnion quadraticSidonBlocks, denseUnion_positive quadraticSidonBlocks,
    denseUnion_infinite quadraticSidonBlocks, denseUnion_isSidon quadraticSidonBlocks, ?_, ?_⟩
  · simpa only [tally] using denseUnion_dense_often quadraticSidonBlocks
  · simpa only [tally] using denseUnion_deep_gaps quadraticSidonBlocks

#print axioms unconditional_sidon_dense_often
#print axioms dense_often_but_not_cube_root
#print axioms dense_often_and_deep_gaps

end AgentC
