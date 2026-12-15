import Submission.LeanPoolPort.QuadraticRootCounting
import Submission.Erdos975SourceAudit
/-!
# A ported quadratic prime-power root calculation

The copied Lean Pool file proves Hensel lifting for square roots modulo odd
prime powers.  This bridge tests it on `X² + 1`, including the exceptional
prime 2.  It is a root-counting statement, not an asymptotic for the divisor
sum and not the arbitrary-degree theorem in `Spec.lean`.
-/

open Polynomial Filter Finset Topology
open scoped NumberField nonZeroDivisors
namespace Erdos975SourceAudit

/-- Root counts for `X²+1` are square-root counts for `−1`. -/
theorem rootcount_X_sq_plus_one_eq_cardSqrts (n : ℕ) [NeZero n] :
    Nat.card {r : ZMod n //
      (((X^2+1 : ℤ[X]).map (Int.castRingHom (ZMod n)))).IsRoot r} =
      QuadraticOrder.cardSqrts n ((-1 : ℤ) : ZMod n) := by
  classical
  have hequiv : {r : ZMod n //
      (((X^2+1 : ℤ[X]).map (Int.castRingHom (ZMod n)))).IsRoot r} ≃
      {r : ZMod n // r^2 = (-1 : ZMod n)} :=
    Equiv.subtypeEquivRight fun r ↦ by simp [Polynomial.IsRoot, eq_neg_iff_add_eq_zero]
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [QuadraticOrder.cardSqrts]

theorem rho_X_sq_plus_one_odd_prime_power
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (hk : 0 < k) :
    polynomialRootCoeff (X^2+1 : ℤ[X]) (p^k) =
      if legendreSym p (-1) = 1 then 2 else 0 := by
  classical
  have hpne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero (p^k) := ⟨pow_ne_zero k hpne⟩
  have hpndiv : ¬(p : ℤ) ∣ (-1 : ℤ) := by
    intro hdvd
    have hdvd' : (p : ℤ) ∣ 1 := dvd_neg.mp hdvd
    have hpone : p ∣ 1 := by exact_mod_cast hdvd'
    exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hpone)
  have hcard := QuadraticOrder.cardSqrts_prime_pow_coprime p hp2 k hk (-1) hpndiv
  have hρ := rootcount_X_sq_plus_one_eq_cardSqrts (p^k)
  have hcast := congrArg (fun n : ℕ ↦ (n : ℝ)) (hρ.trans hcard)
  change (if p^k = 0 then 0 else (Nat.card {r : ZMod (p^k) //
      (((X^2+1 : ℤ[X]).map (Int.castRingHom (ZMod (p^k))))).IsRoot r} : ℝ)) = _
  rw [if_neg (pow_ne_zero k hpne)]
  simpa only [Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero] using hcast

theorem rho_X_sq_plus_one_two : polynomialRootCoeff (X^2+1 : ℤ[X]) 2 = 1 := by
  have hρ := rootcount_X_sq_plus_one_eq_cardSqrts 2
  have h := QuadraticOrder.cardSqrts_two ((-1 : ℤ) : ZMod 2)
  have hnat := hρ.trans h
  change (Nat.card {r : ZMod 2 //
      (((X^2+1 : ℤ[X]).map (Int.castRingHom (ZMod 2)))).IsRoot r} : ℝ) = 1
  exact_mod_cast hnat

theorem no_X_sq_plus_one_mod_four (x : ZMod 4) :
    ¬ (((X^2+1 : ℤ[X]).map (Int.castRingHom (ZMod 4))).IsRoot x) := by
  have h : x ^ 2 + 1 ≠ 0 := by fin_cases x <;> decide
  simpa [Polynomial.IsRoot] using h

theorem rho_X_sq_plus_one_two_power (k : ℕ) (hk : 2 ≤ k) :
    polynomialRootCoeff (X^2+1 : ℤ[X]) (2^k) = 0 := by
  classical
  let φ : ZMod (2^k) →+* ZMod 4 := ZMod.castHom (by
    change 2^2 ∣ 2^k
    exact pow_dvd_pow _ hk) (ZMod 4)
  have hempty : IsEmpty {r : ZMod (2^k) //
      (((X^2+1 : ℤ[X]).map (Int.castRingHom (ZMod (2^k))))).IsRoot r} := by
    constructor
    intro r
    have h := int_poly_eval_natural (X^2+1 : ℤ[X]) φ r.1
    have hz : (((X^2+1 : ℤ[X]).map (Int.castRingHom (ZMod (2^k))))).eval r.1 = 0 := r.2
    rw [hz, map_zero] at h
    exact no_X_sq_plus_one_mod_four (φ r.1) h.symm
  change (if 2^k=0 then 0 else (Nat.card {r : ZMod (2^k) //
      (((X^2+1 : ℤ[X]).map (Int.castRingHom (ZMod (2^k))))).IsRoot r} : ℝ)) = 0
  rw [if_neg (pow_ne_zero k (by decide : 2 ≠ 0))]
  have hcard : Nat.card {r : ZMod (2^k) //
      (((X^2+1 : ℤ[X]).map (Int.castRingHom (ZMod (2^k))))).IsRoot r} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl hempty)
  rw [hcard]
  norm_num

#print axioms rho_X_sq_plus_one_odd_prime_power
#print axioms rho_X_sq_plus_one_two
#print axioms rho_X_sq_plus_one_two_power
end Erdos975SourceAudit
