import Submission.ExceptionalCover

/-! # The high-motion input to the three-dimensional wall estimate

These predicates concern physical isometries of exactly the retained set and use the
original population `n` for both the cutoff and the moment budget. They do not refer
to polynomial selectors, projective frames over extension fields, or auxiliary patches.
-/
namespace Erdos1083.HighMotionSupply
open Filter ExceptionalCover
noncomputable section
attribute [local instance low] Classical.propDecidable

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The inclusive second-moment bound, on every finite choice of physical motions. -/
def moment {X Γ : Type*} (act : Γ → X → X) (Q : Finset X) (n : ℕ) (θ : ℝ) : Prop :=
  ∀ G : Finset Γ, (∑ g ∈ G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass Q Q (act g):ℝ), (mass Q Q (act g):ℝ)^2) ≤
    (n:ℝ)^((10:ℝ)/3+θ)

/-- Geometric input on a retained Euclidean three-cloud with a square-root line cap. -/
def euclidean (θ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ Q : Finset (E 3), Q.card ≤ n → n ≤ 4 * Q.card →
    distinctDistances Q ^ 3 ≤ Q.card ^ 2 →
    (∀ a u : E 3, ‖u‖ = 1 → (Q.filter (fun x => ∃ t : ℝ, x = a + t • u)).card ≤ n.sqrt) →
    moment (fun g : E 3 ≃ᵃⁱ[ℝ] E 3 => g) Q n θ

abbrev site (R : E 4 ≃ₗᵢ[ℝ] E 4) (p : E 4) : Fin 3 → ℝ :=
  ((R p) 0)⁻¹ • fun j => (R p) j.succ

/-- Geometric input on the unit three-sphere, on a prescribed antipode-free cloud and
chart. The palette is computed on the physical cloud, not its gnomonic image. -/
def spherical (θ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (R : E 4 ≃ₗᵢ[ℝ] E 4) (Q : Finset (E 4)),
    (∀ x ∈ Q, ‖x‖ = 1) → (∀ x ∈ Q, -x ∉ Q) → (∀ x ∈ Q, (R x) 0 ≠ 0) →
    Q.card ≤ n → n ≤ 4 * Q.card → distinctDistances Q ^ 3 ≤ Q.card ^ 2 →
    (∀ a b : Fin 3 → ℝ, (Q.filter (fun x => ∃ t : ℝ, site R x = b + t • a)).card ≤ n.sqrt) →
    moment (fun g : E 4 ≃ₗᵢ[ℝ] E 4 => g) Q n θ

end
end Erdos1083.HighMotionSupply
