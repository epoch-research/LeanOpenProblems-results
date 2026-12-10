import Submission.BranchBase

/-! # Projection rows for prime-field branch separation -/

namespace Erdos66.Branch

structure Rows {R : Type} [CommRing R] {b p r : ℕ}
    [Fact p.Prime] [Fact r.Prime] (e : Module.Basis (Fin b) ℤ R)
    (φ : R →+* ZMod p) (ψ : R →+* ZMod r) (d : ℕ) where
  a : Fin d → ZMod p
  L : (Fin b → ZMod r) →ₗ[ZMod r] ZMod r
  equivariance (u : R) (h : Fin b → ZMod r) :
    L (((mulMat e u).map (Int.castRingHom (ZMod r))).mulVec h) = ψ u * L h
  separates (z : ZMod p) (hz : z ≠ 0) : ∃ j : Fin d, ∀ h : Fin b → ℤ,
    (∀ l, (h l).natAbs ≤ p) →
    (∀ l, (h l : ZMod p) = a j * z * φ (e l)) → L (fun l ↦ (h l : ZMod r)) ≠ 0

end Erdos66.Branch
