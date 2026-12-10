import FormalConjecturesUtil
import Submission.HNSix.Defs

/-! # Passing from the stated chromatic number to a coloring of the complex plane -/

namespace HNSix
open SimpleGraph

/-- Entry point for the exact original graph, with the `Set.univ` subtype (no dependence
on the conjecture or any unproved chromatic lower bound). -/
theorem import_plane (hc : chromaticNumber (UnitDistancePlaneGraph Set.univ) = 5) :
    ∃ c : ℂ → Hue, ∀ x y : ℂ, Dist.dist x y = 1 → c x ≠ c y := by
  have h := (UnitDistancePlaneGraph Set.univ).chromaticNumber_le_iff_colorable (n:=5)
  obtain ⟨b⟩ := h.mp (show chromaticNumber (UnitDistancePlaneGraph Set.univ) ≤ ↑(5:ℕ) by rw [hc]; norm_num)
  let p (z : ℂ) : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := ⟨Complex.orthonormalBasisOneI.repr z, Set.mem_univ _⟩
  refine ⟨fun z => b (p z), fun x y hxy => b.valid ?_⟩
  change Dist.dist (Complex.orthonormalBasisOneI.repr x) (Complex.orthonormalBasisOneI.repr y) = 1
  rwa [LinearIsometryEquiv.dist_map]

end HNSix
