import Submission.Up.UpMesh
import Submission.Bridge.Main
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.UnitDistancePlaneGraph

/-! Conditional endpoint: regularity of radial Hilbert kernels at radius `1`
and the open-dense obstruction rule out chromatic number five. -/

namespace UpEnd

open scoped InnerProductSpace

/-- Pull a five-coloring back to complex coordinates, regularize it for a unit-step
law, and apply the open-set bridge. No regularity is assumed of the coloring. -/
theorem openDenseFive_of_colorable
    (reg : ∀ (p : ℝ → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (f : ℂ → H),
      (∀ x y : ℂ, ⟪f x, f y⟫_ℝ = p (dist x y)) → ContinuousAt p 1)
    (hc : (SimpleGraph.UnitDistancePlaneGraph Set.univ).Colorable 5) :
    BPmin.HasOpenDenseFive := by
  obtain ⟨C⟩ := hc
  let e := Complex.orthonormalBasisOneI.repr
  let c (z : ℂ) : Fin 5 := C ⟨e z, Set.mem_univ _⟩
  have hunit (x y : ℂ) (h : dist x y = 1) : c x ≠ c y := by
    apply C.valid
    change dist (e x) (e y) = 1
    exact (e.isometry.dist_eq x y).trans h
  obtain ⟨μ, hμ⟩ := HNBridge.exists_stepLaw
  obtain ⟨d, hd, he⟩ := UpMesh.regularize_from_radial reg c hunit
    hμ.prob hμ.on_unit hμ.negpres hμ.ac
  exact HNBridge.plane_denseOpen_of_aeLegal hμ hd he

/-- Conditional disproof, ready to apply to a radial-continuity theorem and a
proof that the five open independent sets cannot have dense union. -/
theorem chromaticNumber_ne_five
    (reg : ∀ (p : ℝ → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (f : ℂ → H),
      (∀ x y : ℂ, ⟪f x, f y⟫_ℝ = p (dist x y)) → ContinuousAt p 1)
    (hNo : ¬ BPmin.HasOpenDenseFive) :
    (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber ≠ 5 := by
  intro h5
  exact hNo (openDenseFive_of_colorable reg
    (SimpleGraph.chromaticNumber_le_iff_colorable.mp h5.le))

end UpEnd
