import Submission.TransferRawHeavyConversion
import Submission.TransferRawLightPaths

/-!
# Raw-heavy conversion for actual simple paths

This instantiates the finite fiber lemma with all injective ordered paths in
a finite physical host.  The heavy threshold counts *all* host paths with
the same ordered endpoints.  The clean-rich threshold counts only paths
whose proper contiguous subpaths are raw-light.  This proves equation (7)'s
combinatorial inequality, not the estimates that make either term small.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571TransferGraphHeavy

open E571TreeCount E571TransferRawLightPaths E571TransferRawHeavyConversion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All ordered injective non-induced paths of a fixed length in the host. -/
noncomputable def allPaths (G : SimpleGraph V) (j : ℕ) : Finset (Fin (j+1) → V) :=
  E571TreeCount.copies (pathGraph (j+1)) G

/-- An ordered pair of endpoints, so reversing a path generally changes the label. -/
def pathEndpoints (j : ℕ) (f : Fin (j+1) → V) : V × V :=
  (f ⟨0, by omega⟩, f ⟨j, by omega⟩)

/-- A fiber of all paths is exactly the existing raw whole-host path set. -/
theorem allPaths_fiber (G : SimpleGraph V) (j : ℕ) (x y : V) :
    fiber (allPaths G j) (pathEndpoints j) (x,y) = rawPaths G j x y := by
  classical
  ext f
  simp only [fiber, allPaths, pathEndpoints, rawPaths, Finset.mem_filter, Prod.mk.injEq]

/-- The clean fiber is exactly the previously defined canonical clean set. -/
theorem allPaths_cleanFiber (G : SimpleGraph V) (M : ℕ → ℕ) (j : ℕ) (x y : V) :
    cleanFiber (allPaths G j) (pathEndpoints j) (ProperLight G M j) (x,y) =
      cleanPaths G M j x y := by
  classical
  unfold cleanFiber
  rw [allPaths_fiber]
  rfl

/-- Every ordered path whose raw endpoint multiplicity is at least `T`. -/
noncomputable def rawHeavyPaths (G : SimpleGraph V) (j T : ℕ) :
    Finset (Fin (j+1) → V) :=
  heavy (allPaths G j) (pathEndpoints j) T

/-- Every clean ordered path in a fiber containing at least `L` clean paths. -/
noncomputable def cleanRichPaths (G : SimpleGraph V) (M : ℕ → ℕ) (j L : ℕ) :
    Finset (Fin (j+1) → V) :=
  richClean (allPaths G j) (pathEndpoints j) (ProperLight G M j) L

/-- Every ordered path having some heavy proper subpath. -/
noncomputable def uncleanPaths (G : SimpleGraph V) (M : ℕ → ℕ) (j : ℕ) :
    Finset (Fin (j+1) → V) :=
  dirty (allPaths G j) (ProperLight G M j)

/-- The heavy predicate really counts raw whole-host paths, not just the
candidate family or paths respecting any positional roles. -/
theorem mem_rawHeavyPaths (G : SimpleGraph V) (j T : ℕ) (f : Fin (j+1) → V) :
    f ∈ rawHeavyPaths G j T ↔ f ∈ allPaths G j ∧
      T ≤ (rawPaths G j (f ⟨0, by omega⟩) (f ⟨j, by omega⟩)).card := by
  classical
  change f ∈ (allPaths G j).filter (fun p =>
    T ≤ (fiber (allPaths G j) (pathEndpoints j) (pathEndpoints j p)).card) ↔ _
  rw [Finset.mem_filter]
  simp only [pathEndpoints, allPaths_fiber]

/-- The clean-rich predicate counts the canonical clean whole-host fiber. -/
theorem mem_cleanRichPaths (G : SimpleGraph V) (M : ℕ → ℕ) (j L : ℕ)
    (f : Fin (j+1) → V) :
    f ∈ cleanRichPaths G M j L ↔ f ∈ allPaths G j ∧ ProperLight G M j f ∧
      L ≤ (cleanPaths G M j (f ⟨0, by omega⟩) (f ⟨j, by omega⟩)).card := by
  classical
  change f ∈ (allPaths G j).filter (fun p => ProperLight G M j p ∧
    L ≤ (cleanFiber (allPaths G j) (pathEndpoints j) (ProperLight G M j)
      (pathEndpoints j p)).card) ↔ _
  rw [Finset.mem_filter]
  simp only [pathEndpoints, allPaths_cleanFiber]

/-- The equation (7) counting inequality for actual graph paths.  No
forbidden-target or asymptotic hypothesis is assumed. -/
theorem rawHeavyPaths_le_cleanRich_add_twice_unclean
    (G : SimpleGraph V) (M : ℕ → ℕ) (j L T : ℕ) (hT : 2*L ≤ T) :
    (rawHeavyPaths G j T).card ≤
      (cleanRichPaths G M j L).card + 2*(uncleanPaths G M j).card := by
  exact raw_heavy_le_rich_clean_add_twice_dirty
    (allPaths G j) (pathEndpoints j) (ProperLight G M j) L T hT

end E571TransferGraphHeavy
