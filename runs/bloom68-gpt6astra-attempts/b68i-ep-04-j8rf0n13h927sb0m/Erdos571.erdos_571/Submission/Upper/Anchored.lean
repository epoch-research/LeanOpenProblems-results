import Submission.Upper.Anchored.RealBounds

/-!
# The all-length two-anchor upper transfer

For every positive integer `m`, an ordinary extremal upper bound for a connected
bipartite graph `J` transfers to its two-anchor length-`m` subdivision `Bm J c m`.

The proof uses the already proved path/counting and regularization foundations.
The target-specific heavy configuration, recursive admissibility, local and
clean path counts, finite four-role averaging, and the injective fixed-anchor
auxiliary-graph lift are all proved in `Submission.Upper.Anchored.*`.

The argument includes `m = 1` without a separate assumed endpoint theorem. No
nonstandard axioms or changes to the specification are used. A full transitive
axiom audit and boundary-case API checks are in `Submission.Upper.Anchored.Audit`.
-/

open SimpleGraph

namespace Erdos571Proof

/-- **All-length two-anchor upper theorem.** The exponent is exact for every
positive subdivision length, including the one-edge endpoint. -/
theorem upperBound_Bm {V : Type} [Fintype V] (J : SimpleGraph V)
    (c : J.Coloring (Fin 2)) (hconn : J.Connected) (hedge : ∃ v w, J.Adj v w)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hupper : UpperBound J (1 + x))
    (m : ℕ) (hm : 1 ≤ m) :
    UpperBound (Bm J c m) (1 + 1 / ((m : ℝ) + 1 - x)) := by
  classical
  obtain ⟨hε0, hε1⟩ := Anchored.transfer_exponent_pos_lt_one hm hx1
  obtain ⟨K, hK, htransfer⟩ := almostRegular_reduction hε0 hε1
  obtain ⟨A, hA, hAupper⟩ := hupper
  let K' : ℕ := ⌈K⌉₊ + 1
  have hK' : 1 ≤ K' := by dsimp [K']; omega
  have hKK' : K ≤ (K' : ℝ) := by
    have hh := Nat.le_ceil K
    dsimp [K']
    push_cast
    linarith
  obtain ⟨C, hC, hbound⟩ := Anchored.uniform_almost_regular_bound
    (c := c) hm hK' hconn hx0 hx1 hA hAupper
  apply htransfer (Bm J c m)
  refine ⟨C, hC, ?_⟩
  intro n G _ hfree hreg
  apply hbound n G hfree
  have hh : (G.maxDegree : ℝ) ≤ (K' : ℝ) * G.minDegree :=
    hreg.trans (mul_le_mul_of_nonneg_right hKK' (Nat.cast_nonneg _))
  exact_mod_cast hh

end Erdos571Proof
