import Submission.EG184.Approx184Cut
import Submission.EG184.Approx184Reservoir

/-! # The CFS approximate packing theorem

The unqualified public theorem is `EG184Work.cfs_approx`. It has no oracle,
splitting, large-order, or decidable-adjacency assumptions. `cfs_approx_strong`
has exponent `17/9` and cost bound `2n`: splitting at the **local** threshold
avoids the logarithm in the boundary budget.

`CFS.pack_of_oracle` supplies the actual local cycle packings.
`CFS.exists_cfs_reservoir` and `CFS.cfs_split` discharge the two inputs of
`CFS.approx_two_of_inputs`. In particular, even a one-edge original path gets
a return of length at least two through the reservoir.
-/
open SimpleGraph
open scoped Classical

namespace EG184Work
universe u

/-- Stronger local-scale exponent, including the fixed coefficient on cost. -/
theorem cfs_approx_strong : ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    ∃ R ≤ G, (R.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ)^(17/9:ℝ) ∧
      cost (G \ R) ≤ 2 * Fintype.card V :=
  CFS.approx_two_of_inputs le_rfl CFS.cfs_split CFS.cfs_sampled

/-- **Approximate packing (Conlon–Fox–Sudakov).** One uniform natural
constant works for all finite simple graphs, including order zero. -/
theorem cfs_approx : ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    ∃ R ≤ G, (R.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ)^(19/10:ℝ) ∧
      cost (G \ R) ≤ C * Fintype.card V := by
  obtain ⟨C,h⟩ := cfs_approx_strong.{u}
  refine ⟨max C 2, fun {V} inst G ↦ ?_⟩
  obtain ⟨R,hR,he,hc⟩ := h G
  refine ⟨R,hR,he.trans ?_,hc.trans (Nat.mul_le_mul_right _ (le_max_right ..))⟩
  apply mul_le_mul (Nat.cast_le.mpr (le_max_left C 2)) _ (by positivity) (by positivity)
  by_cases hn : Fintype.card V = 0
  · simp [hn, Real.zero_rpow (by norm_num : (17/9:ℝ)≠0), Real.zero_rpow (by norm_num : (19/10:ℝ)≠0)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Fintype.card V)) (by norm_num)

end EG184Work
