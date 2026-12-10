import Submission.SphericalPhysical

/-! # Labelled pin counts in the spherical three-space chart -/

namespace Erdos1083.Sphere3RowSupply
open SphericalCoordinates MvPolynomial Filter
attribute [local instance low] Classical.propDecidable

/-- Good pins and labelled plane-curve incidence counts in the *given* frame of each
retained cloud. Both scale comparisons and the selector budget use the original `n`.
The zero-pivot cut and the polynomial cut count endpoints, not distinct chart directions. -/
def GoodPinSupply : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∀ᶠ n : ℕ in atTop,
    ∀ (Q : Finset (E 4)) (R : Frame 3), UnitCloud Q → (∀ x ∈ Q, R x 0 ≠ 0) →
      Set.InjOn (site R) (Q : Set (E 4)) → Q.card ≤ n → n ≤ 4 * Q.card →
      (distinctDistances Q : ℝ) ≤ (n : ℝ) ^ (2/3 : ℝ) →
      ∃ (G : Finset (E 4)) (B : ℕ), G ⊆ Q ∧ Q.card ≤ 2 * G.card ∧
        (∀ p ∈ G, 8 * (Q.filter fun x => (site R x - site R p) 0 = 0).card ≤ Q.card) ∧
        (∀ p ∈ G, ∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 →
          (Q.filter fun x => (site R x - site R p) 0 ≠ 0 ∧
            eval (fun j : Fin 2 => ((site R x - site R p) 0)⁻¹ * (site R x - site R p) j.succ) f = 0).card ≤
                B * f.totalDegree) ∧
        16 * (B+1) + 1 ≤ ⌈(n : ℝ) ^ (2/3 + ξ)⌉₊

end Erdos1083.Sphere3RowSupply
