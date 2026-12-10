import Submission.AngularFieldRank

/-! # Measurements on a retained directed Euclidean three-dimensional cloud -/
noncomputable section
namespace Erdos1083.EuclideanThreeMeasurements
open AngularFieldRank
open scoped Finset
abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Point := X × X
abbrev dir (p t : X) : X := ‖t-p‖⁻¹ • (t-p)

/-- The tests need only the two indexed unit-direction marginals of a row.
No physical evaluation map on the product of rows is postulated. -/
structure Data (S : Finset Point) (J : ℕ) : Prop where
  fiber : ∀ (p : X) (B : Finset X), (∀ x ∈ B, (p,x) ∈ S) → ∀ u : X,
    (B.filter fun x => dir p x = u).card ≤ 100000000
  pair : ∀ (p : Point) (Z : Finset Point),
    (∀ z ∈ Z, (p.1,z.1) ∈ S) → (∀ z ∈ Z, (p.2,z.2) ∈ S) →
    Marginal (fun z : Z => (dir p.1 z.val.1).ofLp) J ∧
    Marginal (fun z : Z => (dir p.2 z.val.2).ofLp) J
end Erdos1083.EuclideanThreeMeasurements
