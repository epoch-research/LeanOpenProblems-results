import FormalConjecturesUtil

/-! # Finite-set cost API for the integrated shadow argument -/

open SimpleGraph Finset
namespace Erdos548.ShadowGuest
variable {W : Type*} [DecidableEq W] [Fintype W]

def pal (x y : W) : Finset W := (univ.erase x).erase y

/-- Summed scores are unnormalized; `scale` is the weight of one failure on a real dart. -/
structure Laws (H : SimpleGraph W) [DecidableRel H.Adj] (scale : ℕ)
    (cost : Finset W → (Finset W → Prop) → ℕ) : Prop where
  unit_cost : ∀ P, cost P (fun _ ↦ True) = 0
  empty_cost : ∀ x y, H.Adj x y → cost (pal x y) (fun _ ↦ False) = scale
  product : ∀ (P : Finset W) (F J K : Finset W → Prop), Monotone F → Monotone J → Monotone K →
    (∀ A B, Disjoint A B → F A → J B → K (A ∪ B)) → cost P K ≤ cost P F + cost P J
  transfer : ∀ (x : W) (F J : W → Finset W → Prop), (∀ z, Monotone (F z)) →
    (∀ y, Monotone (J y)) → (∀ z ∈ H.neighborFinset x, ∀ y ∈ H.neighborFinset x,
    z ≠ y → ∀ A ⊆ pal x z, y ∉ A → F z A → J y (insert z A)) →
    (∑ y ∈ H.neighborFinset x, cost (pal x y) (J y)) ≤
      scale + ∑ z ∈ H.neighborFinset x, cost (pal x z) (F z)

end Erdos548.ShadowGuest
