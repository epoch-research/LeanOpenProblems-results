import Submission.ReturnsWalk184

/-! # Closing the ready ribbons

Use the reserved fan arms at the two ends, the given physical links, and a
single joint routing of all ordinary gaps in each cluster. Singleton nodes
cost no request. -/
namespace EG184
universe u

/-- At a uniform scale every linked sketch admits simple, mutually
edge-disjoint returns, disjoint from the main traffic. -/
theorem returns_exists : ∃ t₀ : ℕ, ∀ {V : Type u} [Fintype V] {t : ℕ}, t₀ ≤ t →
    ∀ {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P} {D : Ready F}
      (R : Sketch D), Links R → Nonempty (Returns D) := by
  refine ⟨400, ?_⟩
  intro V _ t ht J B P F D R L
  obtain ⟨S⟩ := Returning.serve_all L D.assignEndpoints ht
  exact Returning.assemble S

end EG184
