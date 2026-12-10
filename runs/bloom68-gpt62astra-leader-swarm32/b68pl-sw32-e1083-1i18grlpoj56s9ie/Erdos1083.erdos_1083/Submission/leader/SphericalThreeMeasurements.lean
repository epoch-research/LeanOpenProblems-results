import Submission.HouseholderRows
import Submission.SphericalAngular
import Submission.HighMotionSupply

/-! # Finite three-sphere measurements for passing to the Householder profile

This interface uses only the physical pin rows on a single prescribed cloud and its
actual orthogonal-motion moment. The degree and threshold use the original size `n`.
-/

noncomputable section
namespace Erdos1083.SphericalThreeMeasurements

open SphericalCoordinates AngularFieldRank HouseholderRows HouseholderScale

section PhysicalRows
attribute [local instance] Classical.propDecidable

/-- The finite rows as output by physical great-circle pruning. The definition is
polymorphic, so the pruning theorem's row applies without changing the subtype. -/
def row {X : Type*} (Q : Finset X) (S : Finset (X×X)) (p : X) : Finset X :=
  Q.filter (fun x => (p,x) ∈ S)

/-- Direction multiplicity in the physical row; definitionally the output from pruning. -/
def fiber {X A : Type*} (Q : Finset X) (S : Finset (X×X)) (p : X) (f : X → A) (u : A) : ℕ :=
  ((row Q S p).filter (fun x => f x = u)).card

@[simp] theorem mem_row {X : Type*} (Q : Finset X) (S : Finset (X×X)) (p x : X) :
    x∈row Q S p ↔ x∈Q ∧ (p,x)∈S := Finset.mem_filter

end PhysicalRows

/-- The degree used by physical pruning, expressed without an integer rank parameter. -/
theorem degree_two (n : ℕ) (ξ : ℝ) : degree 2 n ξ = ⌈(n:ℝ)^(2/3+ξ)⌉₊ := by
  rw [degree, show alpha 2 = (2/3 : ℝ) by norm_num [alpha]]

/-- A fixed-cloud ranked certificate from measured physical data on the unit three-sphere.
The row and fiber definitions agree definitionally with physical pruning, so repeated
endpoint labels require no transport in uses of this interface. -/
def ControlLaw (K : Type) [Field K] (fee : ℕ) : Prop :=
  ∀ {Q : Finset (E 4)} {R : Frame 3} {S : Finset (Label (E 4))} {Drow n : ℕ} {ξ : ℝ},
    UnitCloud Q → NoAntipodes Q → Good R Q → S ⊆ Q.offDiag → Q.card^2 ≤ 4*S.card →
    (∀ p, Marginal (fun x : row Q S p => (radial p x.val).ofLp) Drow) →
    (∀ p u, fiber Q S p (radial p) u ≤ 100000000) →
    1 ≤ n → 0 ≤ ξ → Q.card ≤ n → n ≤ 4*Q.card → (distinctDistances Q:ℝ) ≤ (n:ℝ)^(2/3 : ℝ) →
    Drow ≤ ⌈(n:ℝ)^(2/3+ξ)⌉₊ → HighMotionSupply.moment (fun g : Frame 3 => g) Q n ξ →
    ∃ w : Ranked Q (Frame 3) K 2 (degree 2 n ξ), Control w n ξ (allowance 4 fee 100000000)

end Erdos1083.SphericalThreeMeasurements
