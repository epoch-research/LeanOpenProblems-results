import Submission.HouseholderWalls
import Submission.EdgeThinning

/-! # Segment energy from angular caps and small packet closures

`D` is the packet-closure degree, so the angular cap tests walls up to degree
`D + 1`. Its occupancy bound `b` (not `D`) is the strict row threshold for
edge thinning. Smallness of the packet closure is an input `hc`.
-/

namespace Erdos1083.ActualAngularEnergy

open HouseholderWalls
open scoped BigOperators Finset Matrix

variable {K : Type*} [Field K] [Infinite K] {d : ℕ}

/-- Apply the Householder heavy-row bound to every target subcloud `B`.
The neighbors are the directed finite rows `R z`; no symmetry is required. -/
theorem closureBound_of_angularCap {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hM : Mᵀ * M = 1)
    (x y : ι → Site d K) (R : ι → Finset ι) (D b c : ℕ)
    (he : ∀ z ∈ U, ∀ t ∈ U, t ∈ R z → normSq (y t - y z) = normSq (x t - x z))
    (hcap : AngularCap U M x y (fun z t ↦ t ∈ R z) (D + 1) b)
    (hc : ∀ B ⊆ U, ∀ Z ⊆ U,
      (∀ z ∈ Z, InClosure (fun t ↦ y t - M *ᵥ x t) (fun t ↦ y t + M *ᵥ x t) D B z) →
        Z.card ≤ c * B.card) :
    EdgeThinning.ClosureBound R U U b c := by
  intro B hB
  simpa only [EdgeThinning.mass_eq_card] using
    large_rows_le U M hM x y (fun z t ↦ t ∈ R z) D b c he hcap B hB (hc B hB)

/-- Specialize the closure estimate to the matched endpoint labels `P ×ˢ P`.
A collision not charged to a directed edge must have both endpoint labels in
one high cloud `C e`. These clouds need not be disjoint or contained in `P ×ˢ P`. -/
theorem good_segment_bound {X γ : Type*} [MetricSpace X] [DecidableEq X]
    (P : Finset X) (S : Finset (X × X)) (hS : S ⊆ P.offDiag)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hM : Mᵀ * M = 1)
    (x y : X × X → Site d K) (R : X × X → Finset (X × X))
    (E : Finset γ) (C : γ → Finset (X × X)) (D b c : ℕ)
    (he : ∀ z ∈ P ×ˢ P, ∀ t ∈ P ×ˢ P, t ∈ R z → normSq (y t - y z) = normSq (x t - x z))
    (hcap : AngularCap (P ×ˢ P) M x y (fun z t ↦ t ∈ R z) (D + 1) b)
    (hc : ∀ B ⊆ P ×ˢ P, ∀ Z ⊆ P ×ˢ P,
      (∀ z ∈ Z, InClosure (fun t ↦ y t - M *ᵥ x t) (fun t ↦ y t + M *ᵥ x t) D B z) →
        Z.card ≤ c * B.card)
    (hcover : ∀ a ∈ S, ∀ v ∈ S, dist a.1 a.2 = dist v.1 v.2 →
      (a.2, v.2) ∈ R (a.1, v.1) ∨ ∃ e ∈ E, (a.1, v.1) ∈ C e ∧ (a.2, v.2) ∈ C e) :
    S.card ^ 2 ≤ distinctDistances P * (2 * P.card ^ 2 * (b + 1) +
      20 * (Nat.log 2 (P.card ^ 2) + 1) * c * P.card ^ 2 * (b + 1) +
      ∑ e ∈ E, (C e).card ^ 2) :=
  EdgeThinning.good_segment_bound P S hS R E C b c
    (closureBound_of_angularCap (P ×ˢ P) M hM x y R D b c he hcap hc) hcover

end Erdos1083.ActualAngularEnergy
