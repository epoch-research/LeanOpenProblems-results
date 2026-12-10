import Submission.RootMean.RootCount

/-!
A general nonmonic-to-monic root-count bridge away from the leading coefficient.
This works for every modulus where the leading coefficient is a unit, including
all powers of a prime not dividing it.
-/

open Polynomial

namespace RootMean975

/-- Scaling a root by the leading coefficient bijects the congruence roots of a
nonconstant polynomial and its monic integral normalization. -/
noncomputable def rootsModIntegralNormalizationEquiv (f : ℤ[X]) (hd : 1 ≤ f.natDegree)
    (d : ℕ) (hc : IsUnit ((Int.castRingHom (ZMod d)) f.leadingCoeff)) :
    RootsMod f d ≃ RootsMod f.integralNormalization d := by
  let u : (ZMod d)ˣ := hc.unit
  let e : ZMod d ≃ ZMod d :=
    { toFun := fun r => (u : ZMod d) * r
      invFun := fun r => (↑u⁻¹ : ZMod d) * r
      left_inv := fun r => by dsimp; rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun r => by dsimp; rw [← mul_assoc, Units.mul_inv, one_mul] }
  apply e.subtypeEquiv
  intro r
  change f.eval₂ (Int.castRingHom (ZMod d)) r = 0 ↔
    f.integralNormalization.eval₂ (Int.castRingHom (ZMod d)) ((u : ZMod d) * r) = 0
  have hu : (u : ZMod d) = (Int.castRingHom (ZMod d)) f.leadingCoeff := hc.unit_spec
  rw [hu, integralNormalization_eval₂_leadingCoeff_mul hd]
  exact (hc.pow _).mul_right_eq_zero.symm

lemma rho_integralNormalization (f : ℤ[X]) (hd : 1 ≤ f.natDegree)
    (d : ℕ) (hc : IsUnit ((Int.castRingHom (ZMod d)) f.leadingCoeff)) :
    rho f.integralNormalization d = rho f d :=
  (Nat.card_congr (rootsModIntegralNormalizationEquiv f hd d hc)).symm

end RootMean975
