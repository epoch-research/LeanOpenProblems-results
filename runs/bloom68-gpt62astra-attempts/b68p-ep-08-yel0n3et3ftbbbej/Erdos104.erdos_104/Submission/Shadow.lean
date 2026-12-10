import Submission.Thin

/-! # The graph of pairs belonging to ordinary unit circles -/

open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

/-- The vertices on a circle, as a subset of the vertex type. -/
noncomputable def circleVertices (P : Finset ℝ²) (c : Sphere ℝ²) : Finset P := by
  classical exact P.attach.filter (fun x => (x : ℝ²) ∈ c)

@[simp] theorem mem_circleVertices {P : Finset ℝ²} {c : Sphere ℝ²} {x : P} :
    x ∈ circleVertices P c ↔ (x : ℝ²) ∈ c := by
  classical simp [circleVertices]

theorem card_circleVertices (P : Finset ℝ²) (c : Sphere ℝ²) :
    (circleVertices P c).card = {x ∈ (P : Set ℝ²) | x ∈ c}.ncard := by
  classical
  rw [circleVertices, Finset.filter_attach (fun p : ℝ² => p ∈ c) P, Finset.card_map, Finset.card_attach,
    ← Set.ncard_coe_finset, Finset.coe_filter]
  rfl

/-- Two distinct vertices are adjacent if a circle with exactly three input points contains them. -/
def ordinaryShadow (P : Finset ℝ²) : SimpleGraph P where
  Adj x y := x ≠ y ∧ ∃ c ∈ ordinaryUnitCircles P, (x : ℝ²) ∈ c ∧ (y : ℝ²) ∈ c
  symm := ⟨fun _ _ ⟨hne, c, hc, hx, hy⟩ => ⟨hne.symm, c, hc, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Number of triangles in the ordinary-circle pair graph. -/
noncomputable def shadowTriangleCount (P : Finset ℝ²) : ℕ := by
  classical exact ((ordinaryShadow P).cliqueFinset 3).card

end Erdos104
