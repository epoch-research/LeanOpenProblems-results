import Submission.LocalHeavyForcing29
import Submission.LocalForcingTransfer18

/-!
# Unconditional local forcing for every finite anchored target

The positive complete-bipartite forcing theorem transfers to arbitrary finite
parts, even empty ones.  The explicit reservoir size depends only on their
cardinalities and the subdivision length, not on the host or density parameter.
The existential interface is exactly the input required by `HeavyToClean15`.
No restriction on within-part adjacency or positivity of `k` is needed.
-/

namespace Erdos571.FiniteLocalForcing15

universe v w

variable {A : Type v} {B : Type w} [Fintype A] [Fintype B]

/-- Every admissible heavy length forces the actual canonical anchored graph.
The host universe is `0`, as required by the finite-host cleaning interface. -/
theorem finite_localForcing (F : SimpleGraph (A ⊕ B)) (k j : ℕ)
    (hj : 2 ≤ j) (hjk : j ≤ k + 1) :
    BadMassUpper2.LocalForcing.{0, max v w} (AnchoredPaths.graph F k) j
      (HeavyBudgets29.seedSize (Fintype.card A + 1) (Fintype.card B + 1) (k + 1)) := by
  apply AnchoredPaths.localForcing_of_fin_completeBipartite ?_ F k j hj hjk
  intro p q hp hq k j hj hjk
  have hforce := LocalHeavyForcing29.localForcing.{0} p q (k + 1) j hp hq hj hjk
  rw [Nat.add_sub_cancel] at hforce
  exact hforce

/-- One positive reservoir size works for all relevant lengths simultaneously.
For `k = 0`, the length condition is empty. -/
theorem exists_uniform_finite_localForcing (F : SimpleGraph (A ⊕ B)) (k : ℕ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ j : ℕ, 2 ≤ j → j ≤ k + 1 →
      BadMassUpper2.LocalForcing.{0, max v w} (AnchoredPaths.graph F k) j R := by
  refine ⟨HeavyBudgets29.seedSize (Fintype.card A + 1) (Fintype.card B + 1) (k + 1),
    ?_, fun j hj hjk => finite_localForcing F k j hj hjk⟩
  exact (by decide : 1 ≤ 2).trans (HeavyBudgets29.seedSize_ge_two _ _ _)

/-- Exact `hforce` argument of
`HeavyToClean15.exists_clean_thresholds_of_local_forcing` and
`HeavyToClean15.cleanPathAbundance_of_local_forcing`, with `L = k + 1`. -/
theorem exists_finite_localForcing (F : SimpleGraph (A ⊕ B)) (k : ℕ) :
    ∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → ∃ R : ℕ,
      BadMassUpper2.LocalForcing.{0, max v w} (AnchoredPaths.graph F k) j R := by
  intro j hj hjk
  exact ⟨HeavyBudgets29.seedSize (Fintype.card A + 1) (Fintype.card B + 1) (k + 1),
    finite_localForcing F k j hj hjk⟩

end Erdos571.FiniteLocalForcing15
