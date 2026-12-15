import Submission.Flag7CatalogStep0
import Submission.Flag7CatalogStep1
import Submission.Flag7CatalogStep2
import Submission.Flag7CatalogStep3
import Submission.Flag7CatalogStep4
import Submission.Flag7CatalogStep5
import Submission.Flag7CatalogStep6

set_option Elab.async false

/-!
# Complete catalog of triangle-free graphs on seven positions

Completeness is proved internally by deleting and reattaching one vertex,
starting at the empty graph. The candidate lists and extension permutations
were generated externally but every extension witness is kernel checked in
the imported files. No assumption about `geng` or any external graph catalog
is used by this theorem.
-/
namespace FiniteFlagAlgebra.Flag7Catalog

/-- There is one graph on zero vertices. -/
theorem covers0 : Covers reps0 := by
  intro G hs ht
  refine ⟨0, Equiv.refl _, ?_⟩
  intro i
  exact Fin.elim0 i

theorem covers1 : Covers reps1 := covers_step covers0 extensions0
theorem covers2 : Covers reps2 := covers_step covers1 extensions1
theorem covers3 : Covers reps3 := covers_step covers2 extensions2
theorem covers4 : Covers reps4 := covers_step covers3 extensions3
theorem covers5 : Covers reps5 := covers_step covers4 extensions4
theorem covers6 : Covers reps6 := covers_step covers5 extensions5

/-- Every simple labeled triangle-free graph on seven positions is isomorphic
to one of these 107 explicit graphs. -/
theorem covers7 : Covers reps7 := covers_step covers6 extensions6

/-- Turn a candidate adjacency table back into the kernel's uncolored graph. -/
def representative (i : Fin 107) : Configuration (Fin 7) Unit where
  edge := reps7 i
  color _ := ()

/-- The graph catalog covers all seven-position sample tables, including tables
arising from repeated vertex samples in a larger weighted graph. -/
theorem configuration_covered (D : Configuration (Fin 7) Unit)
    (hs : D.Simple) (ht : D.TriangleFree) :
    ∃ (i : Fin 107) (σ : Equiv.Perm (Fin 7)), D = (representative i).pull σ := by
  obtain ⟨i, σ, hσ⟩ := covers7 D.edge hs ht
  refine ⟨i, σ, ?_⟩
  cases D with
  | mk edge color =>
    change (Configuration.mk edge color : Configuration (Fin 7) Unit) =
      Configuration.mk (fun x y => reps7 i (σ x) (σ y)) (fun _ => ())
    rw [Configuration.mk.injEq]
    constructor
    · funext x y
      exact hσ x y
    · funext x
      exact Subsingleton.elim _ _

end FiniteFlagAlgebra.Flag7Catalog
