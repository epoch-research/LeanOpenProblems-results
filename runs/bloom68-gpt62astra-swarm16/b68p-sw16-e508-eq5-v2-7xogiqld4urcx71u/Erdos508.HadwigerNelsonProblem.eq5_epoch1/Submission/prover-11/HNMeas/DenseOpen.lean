import Submission.HNMeas.CircleCompact15
import Submission.HNMeas.PartPeel

/-! # From feasible measurable palettes to a dense open coloring of the plane

The localized unit-circle tests supply the compact family required by the
minimizer. Peeling off open classes yields a dense union, not necessarily a
cover of the plane. Unit-distance independence on each class is pointwise.
-/

namespace OptMin

/-- The compact collision tests for the actual unit-circle displacement law. -/
noncomputable def circleTestFamily : HNMin.TestFamily CircleAC.σ :=
  ⟨CircleCompact15.unitCircleTest, CircleCompact15.compact_unitCircleTest,
    CircleCompact15.unitCircleTest_detect⟩

/-- Whole-plane feasibility for a finite palette supplies disjoint open classes
with dense union. No additional compactness or minimality assumption remains. -/
theorem exists_dense_open_univ {n : ℕ}
    (h : ∃ p : Fin n → ℂ → ℝ, HNMin.Feas CircleAC.σ Set.univ p) :
    ∃ O : Fin n → Set ℂ, (∀ i, IsOpen (O i)) ∧
      Pairwise (fun i j => Disjoint (O i) (O j)) ∧
      (∀ i, ∀ x ∈ O i, ∀ y ∈ O i, ‖x - y‖ ≠ 1) ∧ Dense (⋃ i, O i) := by
  obtain ⟨O, hopen, _, hdisj, hfree, hcover⟩ :=
    exists_dense_open circleTestFamily isOpen_univ h
  exact ⟨O, hopen, hdisj, hfree, fun x => hcover (Set.mem_univ x)⟩

/-- Five-color interface for the geometric stage. -/
theorem exists_dense_open_five
    (h : ∃ p : Fin 5 → ℂ → ℝ, HNMin.Feas CircleAC.σ Set.univ p) :
    ∃ O : Fin 5 → Set ℂ, (∀ i, IsOpen (O i)) ∧
      Pairwise (fun i j => Disjoint (O i) (O j)) ∧
      (∀ i, ∀ x ∈ O i, ∀ y ∈ O i, ‖x - y‖ ≠ 1) ∧ Dense (⋃ i, O i) :=
  exists_dense_open_univ h

end OptMin
