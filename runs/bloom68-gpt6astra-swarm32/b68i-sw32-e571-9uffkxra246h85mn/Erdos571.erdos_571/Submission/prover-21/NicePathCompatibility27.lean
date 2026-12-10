import Submission.LightPathBound27
import Submission.NicePathCounts19

/-!
# Canonical short-good paths and the light-path raw sequence API

Here `ell = k + 1`: `(k + 1) + 3` is definitionally `k + 4`, so a raw
`p : Fin (k + 4) → V` is accepted directly by `Nice G f (k + 1) x y`.
The branch has edge-length `k + 1` and exactly `k` internal positions.
No new path notions are introduced; these lemmas identify the existing APIs.
-/

namespace Erdos571.NicePathCompatibility27

open Finset

variable {V : Type*}

/-- The light-path middle sequence is the canonical branch sequence.
Only the order of addition in the vertex index needs to be rewritten. -/
theorem middle_eq_branchSequence {k : ℕ} (p : Fin (k + 4) → V) :
    LightPathBound27.middle p = NicePathCounts19.branchSequence (ell := k + 1) p := by
  funext i
  simp only [LightPathBound27.middle, NicePathCounts19.branchSequence_apply, Nat.add_comm]

/-- The ordered branch-endpoint keys agree definitionally. -/
theorem key_eq_branchKey {k : ℕ} (p : Fin (k + 4) → V) :
    LightPathBound27.key p = NicePathCounts19.branchKey (ell := k + 1) p := rfl

/-- The light-path support is the canonical branch interior, including `k = 0`.
The two finite indexings both describe full-sequence positions `2, ..., k + 1`. -/
theorem support_eq_branchInterior [DecidableEq V] {k : ℕ} (p : Fin (k + 4) → V) :
    LightPathBound27.support p = NicePathCounts19.branchInterior (ell := k + 1) p := by
  ext z
  simp only [LightPathBound27.support, mem_image, mem_univ, true_and,
    NicePathCounts19.mem_branchInterior]
  constructor
  · rintro ⟨i, hiz⟩
    exact ⟨⟨i.val + 2, by omega⟩,
      by change 2 ≤ i.val + 2; omega,
      by change i.val + 2 ≤ k + 1; omega, hiz⟩
  · rintro ⟨i, hi2, hik, hiz⟩
    refine ⟨⟨i.val - 2, by omega⟩, ?_⟩
    have hi : (⟨(i.val - 2) + 2, by omega⟩ : Fin (k + 4)) = i := by
      apply Fin.ext
      change i.val - 2 + 2 = i.val
      omega
    exact (congrArg p hi).trans hiz

/-- Injectivity from the canonical path predicate, stated for the raw domain. -/
theorem isPathSeq_injective {G : SimpleGraph V} {k : ℕ} {p : Fin (k + 4) → V}
    (hp : GoodPaths24.IsPathSeq G p) : Function.Injective p := hp.1

/-- Consecutive adjacency from the canonical path predicate, with no casts. -/
theorem isPathSeq_adj {G : SimpleGraph V} {k : ℕ} {p : Fin (k + 4) → V}
    (hp : GoodPaths24.IsPathSeq G p) (i : Fin (k + 3)) :
    G.Adj (p i.castSucc) (p i.succ) := hp.2 i

end Erdos571.NicePathCompatibility27
