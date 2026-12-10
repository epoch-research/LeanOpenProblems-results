import Submission.Cert
import Submission.Neighbors
import Submission.Realize
import Submission.Supports

/-! # A convex-independent 145-point unit-distance counterexample

The 29 base sites consist of two reflected groups of ten and nineteen; five
rotated copies give the complete set. `Realize` certifies a solution to the
seed equations and bounds its coordinates. The strict supporting inequalities
and the four distinct unit neighbors are checked separately on this solution.
-/

namespace E97Witness

open EuclideanGeometry Erdos97.Cert

/-- In fact the same radius, one, works for every vertex. -/
theorem unitCounterexample : ∃ A : Finset ℝ², A.card = 145 ∧ ConvexIndep (A : Set ℝ²) ∧
    ∀ p ∈ A, 4 ≤ (A.filter fun q ↦ dist p q = 1).card := by
  obtain ⟨z, hz, hg⟩ := exists_configuration
  have hsup : StrictSupports (wx z) (wy z) bx byy := supports z hz
  have hc := convexIndependent_of_support hsup
  refine ⟨points (wx z) (wy z), ?_, ?_, ?_⟩
  · rw [points, Finset.card_image_of_injective _ hc.injective]
    simp
  · rw [points, Fintype.coe_image_univ]
    exact convexIndependent_set_iff_notMem_convexHull_sdiff.mp hc.range
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    have hd (t : Fin 4) : sqDist (wx z) (wy z) i (nbr i t) = 1 := nbr_dist z hg i t
    simpa only [Real.sqrt_one] using
      le_card_filter_of_neighbors hc.injective i (nbr i) (nbr_injective i) 1 hd

end E97Witness
