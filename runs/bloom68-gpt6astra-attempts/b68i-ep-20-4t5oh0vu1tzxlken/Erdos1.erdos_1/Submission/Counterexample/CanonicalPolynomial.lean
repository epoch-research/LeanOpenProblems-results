import Submission.Counterexample.TreeBase
import Submission.Counterexample.Parameters

/-!
# The canonical frontier polynomial identity

The full-cube and frontier generating polynomials satisfy recursive product and
inclusion-exclusion formulas. Their exact identity is proved over `ℤ[X]`, without
fractions, division, or cancellation of polynomial factors.
-/

namespace Erdos1Counterexample

open Polynomial

/-- The generating polynomial of all canonical cube values. -/
noncomputable def fullPoly (k : ℕ) : ℤ[X] :=
  ∑ x : Cube k, X ^ canonical k x

/-- The generating polynomial of the canonical values on the recursive frontier. -/
noncomputable def frontPoly (k : ℕ) : ℤ[X] :=
  ∑ x ∈ fronts k, X ^ canonical k x

theorem expand_fullPoly (k a : ℕ) :
    expand ℤ a (fullPoly k) = ∑ x : Cube k, (X : ℤ[X]) ^ (a * canonical k x) := by
  simp only [fullPoly, map_sum, map_pow, expand_X, ← pow_mul]

theorem expand_frontPoly (k a : ℕ) :
    expand ℤ a (frontPoly k) = ∑ x ∈ fronts k, (X : ℤ[X]) ^ (a * canonical k x) := by
  simp only [frontPoly, map_sum, map_pow, expand_X, ← pow_mul]

open scoped Classical in
theorem frontPoly_eq_sum_ite (k : ℕ) :
    frontPoly k = ∑ x : Cube k, if IsFront k x then (X : ℤ[X]) ^ canonical k x else 0 := by
  classical
  simp only [frontPoly, fronts, Finset.sum_filter]

@[simp] theorem fullPoly_zero : fullPoly 0 = 1 + X := by
  change (∑ b : Bool, (X : ℤ[X]) ^ b.toNat) = _
  simp [add_comm]

@[simp] theorem frontPoly_zero : frontPoly 0 = 1 := by
  classical
  rw [frontPoly_eq_sum_ite]
  change (∑ b : Bool, @ite ℤ[X] (b = false) (Classical.propDecidable _)
    (X ^ b.toNat) 0) = 1
  simp

/-- The middle bit contributes the factor `1 + X ^ modulus (k + 1)`. -/
theorem fullPoly_succ (k : ℕ) :
    fullPoly (k + 1) = (1 + X ^ modulus (k + 1)) *
      expand ℤ (alpha k) (fullPoly k) * expand ℤ (beta k) (fullPoly k) := by
  classical
  rw [expand_fullPoly, expand_fullPoly]
  change (∑ x : Cube k × Bool × Cube k, (X : ℤ[X]) ^ canonical (k + 1) x) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, canonical,
    Bool.toNat_true, Bool.toNat_false, mul_one, mul_zero, pow_add,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem weighted_or {S : Type*} [Ring S]
    (p q : Prop) [Decidable p] [Decidable q] (a b : S) :
    (if p ∨ q then a * b else 0) =
      a * (if q then b else 0) + (if p then a else 0) * b -
        (if p then a else 0) * (if q then b else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- The frontier recursion is inclusion-exclusion for the two child frontiers. -/
theorem frontPoly_succ (k : ℕ) :
    frontPoly (k + 1) =
      expand ℤ (alpha k) (fullPoly k) * expand ℤ (beta k) (frontPoly k) +
      expand ℤ (alpha k) (frontPoly k) * expand ℤ (beta k) (fullPoly k) -
      expand ℤ (alpha k) (frontPoly k) * expand ℤ (beta k) (frontPoly k) := by
  classical
  rw [frontPoly_eq_sum_ite]
  simp only [expand_fullPoly, expand_frontPoly, fronts, Finset.sum_filter]
  change (∑ x : Cube k × Bool × Cube k,
    if IsFront (k + 1) x then (X : ℤ[X]) ^ canonical (k + 1) x else 0) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, IsFront, canonical,
    Bool.toNat_false, Bool.toNat_true, Bool.true_eq_false, false_and,
    true_and, ite_false, Finset.sum_const_zero, zero_add,
    mul_zero, pow_add, pow_zero, mul_one]
  simp_rw [weighted_or, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]

/-- A division-free form of the algebraic step in the frontier recursion. -/
theorem frontier_ring_identity {S : Type*} [CommRing S]
    (A C D BA BB FA FB : S)
    (hA : (1 - A) * FA = (1 - C) * BA)
    (hB : (1 - A * D) * FB = (1 - D) * BB) :
    (1 - A * D) * (BA * FB + FA * BB - FA * FB) =
      (1 - C * D) * BA * BB := by
  linear_combination (BA - FA) * hB + D * BB * hA

private theorem beta_mul_cubeSize (k : ℕ) :
    beta k * cubeSize k = cubeSize (k + 1) := by
  rw [beta, cubeSize_succ]
  ring

private theorem alpha_cubeSize_add_beta_modulus (k : ℕ) :
    alpha k * cubeSize k + beta k * modulus k = cubeSize (k + 1) := by
  unfold alpha beta
  rw [cubeSize_succ]
  calc
    2 * (cubeSize k - modulus k) * cubeSize k + 2 * cubeSize k * modulus k =
        2 * cubeSize k * (cubeSize k - modulus k + modulus k) := by ring
    _ = 2 * cubeSize k ^ 2 := by
      rw [Nat.sub_add_cancel (modulus_le_cubeSize k)]
      ring

private theorem alpha_modulus_add_beta_modulus (k : ℕ) :
    alpha k * modulus k + beta k * modulus k = 2 * modulus (k + 1) := by
  rw [← add_mul, alpha_add_beta, modulus_succ]
  ring

/-- The exact canonical frontier identity, valid at every tree depth. -/
theorem canonical_frontier_identity (k : ℕ) :
    (1 - (X : ℤ[X]) ^ cubeSize k) * frontPoly k =
      (1 - X ^ modulus k) * fullPoly k := by
  induction k with
  | zero =>
      rw [cubeSize_zero, modulus_zero, fullPoly_zero, frontPoly_zero]
      ring
  | succ k ih =>
      have hA := congrArg (expand ℤ (alpha k)) ih
      have hB := congrArg (expand ℤ (beta k)) ih
      simp only [map_mul, map_sub, map_one, map_pow, expand_X, ← pow_mul] at hA hB
      have hpow : (X : ℤ[X]) ^ (beta k * cubeSize k) =
          X ^ (alpha k * cubeSize k) * X ^ (beta k * modulus k) := by
        rw [← pow_add, alpha_cubeSize_add_beta_modulus, beta_mul_cubeSize]
      rw [hpow] at hB
      have h := frontier_ring_identity _ _ _ _ _ _ _ hA hB
      rw [frontPoly_succ, fullPoly_succ]
      calc
        _ = (1 - X ^ (2 * modulus (k + 1))) *
              expand ℤ (alpha k) (fullPoly k) * expand ℤ (beta k) (fullPoly k) := by
          simpa only [← pow_add, alpha_cubeSize_add_beta_modulus,
            alpha_modulus_add_beta_modulus] using h
        _ = _ := by
          rw [two_mul, pow_add]
          ring

end Erdos1Counterexample
