import Submission.SparseStep
import Submission.DenseStep

/-!
# Linear cycle and edge partitions

The induction budget is a constant times `orderPotential n = n * (2 - 1/ℓ)`,
where `ℓ = 1 + ⌊log₂ n⌋`. In particular the budget never exceeds a constant times `n`.
The pieces in `Packs` partition an edge **multiset**: reusing a physical edge is not allowed.

* **Sparse case** (`within_sparse`): if there are at most `n²/ℓ³²` edges, strip long
  cycles. Bounded circumference gives small separators in the rest. The resulting
  subgraphs have order at most `n/2` and total order at most `n + O(n/ℓ⁸)`.
  The drop in the dyadic rank pays for the stripped cycles and the duplicated vertices.
* **Dense case** (`within_dense`): select nested sets `A ⊆ P` that expand across cuts,
  with `|P| = O(|A|)` and few edges from `A` to the complement of `P`. Split this
  boundary at a finer scale. Most vertices of `A` occur in only one small boundary
  piece. Give these vertices distinct labels *within* each piece and reuse labels
  *across* pieces, treating edges to shared boundary vertices separately. This gives
  a smaller simple graph. In lifting a cycle, each visit to a label is replaced by a
  short path in `A` between the corresponding physical vertices. The path avoids the
  other visits on its cycle; degree and length bounds keep routes edge-disjoint.
* **Internal remainder** (`Terminal.exists_reduction_large`): routing consumes only a
  bounded fraction of each internal cut of `P`. In this still-expanding graph, two
  small disjoint sets of vertices suffice to close path partitions by private return
  paths. The nonrecursive cost is `O(|P|)`; the only remaining edges are supported
  on at most `|P|^(4/5)` vertices. Together the two recursive graphs in the dense case
  save enough order to pay all these costs.

-/

namespace EG184
universe u

private theorem within_all_orders {N : ℕ} {C : ℚ} (largeN : 2^(2^64) ≤ N)
    (base : (N : ℚ) ≤ C) (sparseC : 16 ≤ C) (denseC : (denseC0 : ℚ) ≤ C) (n : ℕ) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Fintype.card V = n → Within C G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hn
    classical
    subst n
    have smaller : Smaller.{u} C (Fintype.card V) := by
      intro W _ H hlt
      exact ih (Fintype.card W) hlt H rfl
    by_cases initial : Fintype.card V < N
    · apply SparseStep.within_initial G
      exact (show (Fintype.card V : ℚ) ≤ N by exact_mod_cast initial.le).trans base
    have large := selector_large_of_le (largeN.trans (le_of_not_gt initial))
    by_cases sparse : G.edgeFinset.card * (selectorEll (Fintype.card V))^32 ≤ (Fintype.card V)^2
    · exact within_sparse G sparseC large sparse smaller
    · exact within_dense G denseC large (lt_of_not_ge sparse) smaller

open scoped Classical in
/-- A single linear budget suffices simultaneously for all graphs. -/
theorem linear_packing : ∃ K : ℚ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    ∃ k : ℕ, Packs G.edgeFinset k ∧ (k : ℚ) ≤ K * Fintype.card V := by
  let N : ℕ := 2^(2^64)
  let C : ℚ := max (N : ℚ) (max (denseC0 : ℚ) 16)
  have c₀ : 16 ≤ C := (le_max_right ..).trans (le_max_right ..)
  have c₁ : (denseC0 : ℚ) ≤ C := (le_max_left ..).trans (le_max_right ..)
  have cn : 0 ≤ C := (by decide : (0 : ℚ) ≤ 16).trans c₀
  refine ⟨C * 2, ?_⟩
  intro V _ G
  obtain ⟨k, hp, hk⟩ := within_all_orders (N := N) le_rfl (le_max_left ..) c₀ c₁ _ G rfl
  exact ⟨k, hp, (hk.trans (mul_le_mul_of_nonneg_left (orderPotential_le _) cn)).trans_eq
    (mul_assoc ..).symm⟩

end EG184
