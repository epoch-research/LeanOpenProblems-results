import Submission.ClusterPrep

namespace Erdos184
noncomputable section
open scoped Classical
open Finset
universe u v
variable {W : Type u} {K : Type v} [Fintype W]

/-- A fiber of a finite cluster assignment. -/
def cell (cl : W → K) (k : K) : Finset W := univ.filter (fun x => cl x = k)

@[simp] theorem mem_cell {cl : W → K} {k : K} {x : W} :
    x ∈ cell cl k ↔ cl x = k := by simp [cell]

/-- Prepared instance with sparse or capped intercluster supplies. -/
structure ClusterApprox (A : SimpleGraph W) (cl : W → K) (s L M T : ℕ)
    (supply : K → K → Finset (W × W)) : Prop where
  sturdy (i : K) : ClusterSturdy A s (cell cl i)
  nonsingleton (i : K) : 2 ≤ (cell cl i).card
  supplyValid (i j : K) (p : W × W) : p ∈ supply i j →
    cl p.1 = i ∧ cl p.2 = j ∧ A.Adj p.1 p.2 ∧ i ≠ j
  diag (i : K) : supply i i = ∅
  symm (i j : K) (x y : W) : (x,y) ∈ supply i j ↔ (y,x) ∈ supply j i
  supplySize (i j : K) : (supply i j).card ≤ M
  minSize (i j : K) : supply i j = ∅ ∨ T ≤ (supply i j).card
  supL (i j : K) (x : W) : linkLoad Prod.fst (supply i j) x ≤ L
  supR (i j : K) (x : W) : linkLoad Prod.snd (supply i j) x ≤ L
  allOrRich (i j : K) : i ≠ j → M ≤ (supply i j).card ∨
    ∀ x y, cl x = i → cl y = j → A.Adj x y → (x,y) ∈ supply i j

end
end Erdos184
