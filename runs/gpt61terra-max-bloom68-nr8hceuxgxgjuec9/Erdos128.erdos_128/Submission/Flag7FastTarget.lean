import Submission.Flag7Soundness
import Submission.Flag7DegreeChecks

set_option Elab.async false

/-!
# A computable graph-theoretic target

The degree tests replace permutation-existential motif recognition by exact
local degree checks. The equivalence is proved for every simple triangle-free
configuration, using the complete graph catalogs.
-/
namespace FiniteFlagAlgebra.Flag7

open Finset FiniteFlagAlgebra.Flag7Degree
open scoped BigOperators

/-- A faster local target using degree tests. It is only asserted equivalent
to `rawTarget` on simple triangle-free graphs. -/
def rawTargetFast (D : Configuration (Fin 7) Unit) : ℚ :=
  (if cycleTest (D.pull (initialPositions (r := 4) (s := 3))) then 1 else 0) +
  (1 / 2) * (if matchingTest (D.pull (initialPositions (r := 4) (s := 3))) then 1 else 0) +
  (19 / 80) *
    ((if dominoTest (D.pull (initialPositions (r := 6) (s := 1))) then 1 else 0) +
     (if pendantTest (D.pull (initialPositions (r := 6) (s := 1))) then 1 else 0) +
     (if cycle5Test (D.pull (initialPositions (r := 6) (s := 1))) then 1 else 0)) -
  (3 / 2) * (edgeIndicator ℚ (D.pull pair1) * edgeIndicator ℚ (D.pull pair2)) +
  (6 / 25) * edgeIndicator ℚ (D.pull (initialPositions (r := 2) (s := 5)))

/-- Exact pointwise replacement by the graph-degree tests. -/
theorem rawTarget_eq_fast (D : Configuration (Fin 7) Unit)
    (hs : D.Simple) (ht : D.TriangleFree) : rawTarget ℚ D = rawTargetFast D := by
  let f4 := initialPositions (r := 4) (s := 3)
  let f6 := initialPositions (r := 6) (s := 1)
  have hs4 : (D.pull f4).Simple := hs.pull f4
  have ht4 : (D.pull f4).TriangleFree := ht.pull f4
  have hs6 : (D.pull f6).Simple := hs.pull f6
  have ht6 : (D.pull f6).TriangleFree := ht.pull f6
  dsimp only [f4] at hs4 ht4
  dsimp only [f6] at hs6 ht6
  simp only [rawTarget, rawTargetFast, inducedIndicator,
    cycleTest_iff _ hs4 ht4, matchingTest_iff _ hs4 ht4,
    dominoTest_iff _ hs6 ht6, pendantTest_iff _ hs6 ht6, cycle5Test_iff _ hs6 ht6]

/-- Symmetrized efficient target, with exactly the same normalization. -/
def targetFast (D : Configuration (Fin 7) Unit) : ℚ := symmetrize rawTargetFast D

/-- The accelerated target is exactly the original induced-density target
on every simple triangle-free seven-position graph. -/
theorem target_eq_fast (D : Configuration (Fin 7) Unit)
    (hs : D.Simple) (ht : D.TriangleFree) : target ℚ D = targetFast D := by
  unfold target targetFast symmetrize
  congr 1
  apply Finset.sum_congr rfl
  intro σ hσ
  exact rawTarget_eq_fast (D.pull σ) (hs.pull σ) (ht.pull σ)

end FiniteFlagAlgebra.Flag7
