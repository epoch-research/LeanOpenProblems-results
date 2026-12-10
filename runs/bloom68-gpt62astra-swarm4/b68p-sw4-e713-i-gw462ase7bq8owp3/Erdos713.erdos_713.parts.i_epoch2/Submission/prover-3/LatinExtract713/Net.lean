import Submission.Twins713.Common

/-! A three-pencil partial Latin array with all roles in the original graph. -/

namespace Erdos713.LatinExtract
open Finset SimpleGraph Erdos713.Twins
open scoped Classical
variable {V : Type*} [Fintype V]

/-- A partial Latin array whose directions, tags and entries are *actual host vertices*.
No disjoint copies of the host are used. The array is indexed by its filled cells. -/
structure CleanNet (G : SimpleGraph V) (D : ℕ) where
  hub : V
  dir : Fin 3 → V
  dir_inj : Function.Injective dir
  incident : ∀ i, G.Adj (dir i) hub
  unique_hub : ∀ i j, i ≠ j → cn G (dir i) (dir j) = {hub}
  pencil : Fin 3 → Finset V
  pencil_spec : ∀ i l, l ∈ pencil i ↔ G.Adj (dir i) l ∧ l ≠ hub ∧ ∀ j, l ≠ dir j
  pencil_cap : ∀ i, (pencil i).card ≤ D
  pencil_disjoint : ∀ i j, i ≠ j → Disjoint (pencil i) (pencil j)
  corners : Finset V
  corner_hub : ∀ p ∈ corners, p ≠ hub
  corner_dir : ∀ p ∈ corners, ∀ i, p ≠ dir i
  corner_pencil : ∀ p ∈ corners, ∀ i, p ∉ pencil i
  tag : Fin 3 → ↥corners → V
  tag_mem : ∀ i p, tag i p ∈ pencil i
  tag_unique : ∀ i (p : ↥corners), cn G (dir i) p.val = {tag i p}
  latin : ∀ i j, i ≠ j → Function.Injective (fun p : ↥corners ↦ (tag i p, tag j p))

end Erdos713.LatinExtract
