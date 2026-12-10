import Mathlib

/-!
The elementary one-variable step needed after Chevalley elimination in a
fixed algebraic family. It is NOT a finite-field Lang–Weil substitute by itself:
the ambient field here is infinite (for example an algebraic closure).
-/

open scoped BigOperators
open Polynomial

namespace Submission.Lower.Geometry

variable {K ι : Type*} [Field K] [Fintype ι]

/-- A basic constructible subset of the affine line. -/
def basicLineSet (f : K[X]) (g : ι → K[X]) : Set K :=
  {x | f.eval x ≠ 0 ∧ ∀ i, (g i).eval x = 0}

/-- A finite basic constructible subset of an infinite field has a cardinality
bounded by the degrees of its defining equations, regardless of the inequation.
In a parameterized family these degrees are bounded before specializing parameters. -/
theorem ncard_basicLineSet_le [Infinite K] (f : K[X]) (g : ι → K[X])
    (hs : (basicLineSet f g).Finite) :
    (basicLineSet f g).ncard ≤ ∑ i, (g i).natDegree := by
  classical
  by_cases hg : ∃ i, g i ≠ 0
  · obtain ⟨i, hi⟩ := hg
    have hsub : basicLineSet f g ⊆ (g i).rootSet K := by
      intro x hx
      apply (Polynomial.mem_rootSet_of_ne hi).mpr
      simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
        using hx.2 i
    calc
      (basicLineSet f g).ncard ≤ ((g i).rootSet K).ncard :=
        Set.ncard_le_ncard hsub ((g i).rootSet_finite K)
      _ ≤ (g i).natDegree := (g i).ncard_rootSet_le K
      _ ≤ ∑ j, (g j).natDegree :=
        Finset.single_le_sum (f := fun j => (g j).natDegree)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  · have hz : ∀ i, g i = 0 := by simpa using hg
    by_cases hf : f = 0
    · simp [basicLineSet, hf]
    · have hinf : (basicLineSet f g).Infinite := by
        convert (Polynomial.finite_setOfPred_isRoot hf).infinite_compl using 1
        ext x
        simp [basicLineSet, hz, Polynomial.IsRoot]
      exact False.elim (hinf hs)

/-- The finite-union version: after projecting a fixed constructible family
to one coordinate, the right-hand side has a uniform bound under specialization. -/
theorem ncard_constructibleLine_union_le [Infinite K] {κ : Type*} [Fintype κ]
    (n : κ → ℕ) (f : κ → K[X]) (g : (j : κ) → Fin (n j) → K[X])
    (hs : (⋃ j, basicLineSet (f j) (g j)).Finite) :
    (⋃ j, basicLineSet (f j) (g j)).ncard ≤ ∑ j, ∑ i, (g j i).natDegree := by
  calc
    _ ≤ ∑ j, (basicLineSet (f j) (g j)).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      ncard_basicLineSet_le (f j) (g j) (hs.subset (Set.subset_iUnion (fun j => basicLineSet (f j) (g j)) j))

end Submission.Lower.Geometry
