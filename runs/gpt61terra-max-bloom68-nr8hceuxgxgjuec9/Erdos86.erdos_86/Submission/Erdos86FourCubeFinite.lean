import Submission.Erdos86FourCubeCheck1
import Submission.Erdos86FourCubeCheck2
import Submission.Erdos86FourCubeCheck3
import Submission.Erdos86FourCubeCheck4
import Submission.Erdos86FourCubeCheck5

/-!
# Finite Q4 degree inequality

The five kernel-checked propositional certificates imply that the number of
vertices of degree one or two is at least three times the number of degree-four
vertices.  The counting circuits are identified with ordinary natural sums.
-/
namespace Erdos86FourCube
open Q4Finite Q4Proof Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def lowNat (g : Fin 32 → Bool) : ℕ :=
  ∑ v : Fin 16, if ((bdeg g v) == (1 : BitVec 3)) || ((bdeg g v) == (2 : BitVec 3)) then 1 else 0

def centerNat (g : Fin 32 → Bool) : ℕ :=
  ∑ v : Fin 16, if ((bdeg g v) == (4 : BitVec 3)) then 1 else 0

lemma numTrue_sum (xs : List Bool) : numTrue xs = (xs.map (fun b => if b then (1 : ℕ) else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [numTrue, ih]

lemma numTrue_centerList (g : Fin 32 → Bool) : numTrue (centerList g) = centerNat g := by
  have hv : centerList g = (List.ofFn (centerB g)).reverse := by rfl
  rw [hv, numTrue_sum, List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn]
  rfl

lemma numTrue_lowList (g : Fin 32 → Bool) : numTrue (lowList g) = lowNat g := by
  have hv : lowList g = (List.ofFn (lowB g)).reverse := by rfl
  rw [hv, numTrue_sum, List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The Q4 Boolean certificate: at least three low vertices per full vertex. -/
theorem q4_finite_count (g : Fin 32 → Bool) (hf : Q4Atoms.squarefree g = true) :
    3 * centerNat g ≤ lowNat g := by
  have h5 : numTrue (centerList g) < 5 := by
    by_contra hn
    exact imposs5 g hf (by omega)
  have hc : numTrue (centerList g) = 0 ∨ numTrue (centerList g) = 1 ∨
      numTrue (centerList g) = 2 ∨ numTrue (centerList g) = 3 ∨
      numTrue (centerList g) = 4 := by omega
  rw [← numTrue_centerList, ← numTrue_lowList]
  rcases hc with hc | hc | hc | hc | hc
  · omega
  · by_contra hn
    exact imposs1 g hf (by omega) (by omega)
  · by_contra hn
    exact imposs2 g hf (by omega) (by omega)
  · by_contra hn
    exact imposs3 g hf (by omega) (by omega)
  · by_contra hn
    exact imposs4 g hf (by omega) (by omega)

#print axioms q4_finite_count

end Erdos86FourCube
