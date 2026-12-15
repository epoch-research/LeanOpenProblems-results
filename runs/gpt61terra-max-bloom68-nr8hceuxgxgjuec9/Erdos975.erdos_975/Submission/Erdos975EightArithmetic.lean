import Submission.Erdos975QuadraticArithmetic

/-!
# Congruence roots of `X² ± 2` and characters modulo eight

This is an independent elementary quadratic-character route: the root
coefficients are exactly `μ² * χ`, with `χ` equal to the appropriate
primitive quadratic character modulo 8.  In particular, the prime 2 is
handled explicitly.  This module does not import the specification or the
ideal-counting proof of the general root mean.
-/

open Polynomial Filter Finset Topology Nat
open scoped ArithmeticFunction.zeta
namespace Erdos975EightArithmetic

open Erdos975SourceAudit Erdos975QuadraticArithmetic

/-- `negative = false` denotes the radicand `2`; `true` denotes `-2`. -/
def radicand (negative : Bool) : ℤ := if negative then -2 else 2

/-- The polynomials are respectively `X² - 2` and `X² + 2`. -/
noncomputable def quadratic (negative : Bool) : ℤ[X] := X ^ 2 - C (radicand negative)

/-- The primitive quadratic character attached to the chosen radicand. -/
def character (negative : Bool) : DirichletCharacter ℤ 8 :=
  if negative then ZMod.χ₈' else ZMod.χ₈

/-- The real-valued arithmetic function associated to the character. -/
noncomputable def chi8 (negative : Bool) : ArithmeticFunction ℝ :=
  (toArithmeticFunction (fun n : ℕ ↦ character negative (n : ZMod 8)) : ArithmeticFunction ℤ)

lemma chi8_apply (negative : Bool) (n : ℕ) :
    chi8 negative n = (character negative (n : ZMod 8) : ℝ) := by
  by_cases h : n = 0
  · subst n
    cases negative <;> simp [chi8, toArithmeticFunction, character, ZMod.χ₈, ZMod.χ₈']
  · change (((toArithmeticFunction (fun n : ℕ ↦ character negative (n : ZMod 8)) :
        ArithmeticFunction ℤ) n : ℤ) : ℝ) = _
    rw [← DirichletCharacter.apply_eq_toArithmeticFunction_apply (character negative) h]

lemma chi8_mul (negative : Bool) (m n : ℕ) :
    chi8 negative (m * n) = chi8 negative m * chi8 negative n := by
  simp [chi8_apply, Nat.cast_mul, map_mul]

lemma chi8_pow (negative : Bool) (n k : ℕ) :
    chi8 negative (n ^ k) = (chi8 negative n) ^ k := by
  simp [chi8_apply, Nat.cast_pow, map_pow]

lemma chi8_one (negative : Bool) : chi8 negative 1 = 1 := by simp [chi8_apply]

lemma chi8_multiplicative (negative : Bool) : (chi8 negative).IsMultiplicative := by
  refine ⟨chi8_one negative, ?_⟩
  intro m n _
  exact chi8_mul negative m n

lemma chi8_two (negative : Bool) : chi8 negative 2 = 0 := by
  cases negative <;> norm_num [chi8_apply, character, ZMod.χ₈, ZMod.χ₈']

/-- Modulo any positive modulus, quadratic roots are exactly square roots of
its radicand. -/
theorem rootcount_quadratic_eq_cardSqrts (d : ℤ) (n : ℕ) [NeZero n] :
    Nat.card {r : ZMod n //
      (((X ^ 2 - C d : ℤ[X]).map (Int.castRingHom (ZMod n)))).IsRoot r} =
      QuadraticOrder.cardSqrts n (d : ZMod n) := by
  classical
  have hequiv : {r : ZMod n //
      (((X ^ 2 - C d : ℤ[X]).map (Int.castRingHom (ZMod n)))).IsRoot r} ≃
      {r : ZMod n // r ^ 2 = (d : ZMod n)} :=
    Equiv.subtypeEquivRight fun r ↦ by simp [Polynomial.IsRoot, sub_eq_zero]
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [QuadraticOrder.cardSqrts]

lemma prime_not_dvd_radicand (negative : Bool) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ (p : ℤ) ∣ radicand negative := by
  have hpndiv : ¬ p ∣ 2 := by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact hp.ne_one h
    · exact hp2 h
  intro h
  apply hpndiv
  cases negative with
  | false =>
    have h' : (p : ℤ) ∣ (2 : ℤ) := by simpa [radicand] using h
    exact_mod_cast h'
  | true =>
    have h' : (p : ℤ) ∣ (2 : ℤ) := by simpa [radicand] using dvd_neg.mpr h
    exact_mod_cast h'

/-- The odd-prime character agrees with the Legendre symbol by quadratic
reciprocity, for both signs. -/
lemma legendre_radicand_eq (negative : Bool) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (radicand negative) = character negative (p : ZMod 8) := by
  cases negative <;> simp [radicand, character, legendreSym.at_two hp2,
    legendreSym.at_neg_two hp2]

lemma chi8_prime_odd_cases (negative : Bool) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    chi8 negative p = 1 ∨ chi8 negative p = -1 := by
  have hpndiv := prime_not_dvd_radicand negative p (Fact.out : p.Prime) hp2
  have hz : ((radicand negative : ℤ) : ZMod p) ≠ 0 := by
    intro h
    exact hpndiv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have h := legendreSym.eq_one_or_neg_one p hz
  rw [legendre_radicand_eq negative p hp2] at h
  rcases h with h | h
  · left; simp [chi8_apply, h]
  · right; simp [chi8_apply, h]

/-- The Hensel count at an odd prime power. -/
theorem rho_quadratic_odd_prime_power (negative : Bool)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (hk : 0 < k) :
    polynomialRootCoeff (quadratic negative) (p ^ k) =
      if legendreSym p (radicand negative) = 1 then 2 else 0 := by
  classical
  have hpne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hpne⟩
  have hcard := QuadraticOrder.cardSqrts_prime_pow_coprime p hp2 k hk (radicand negative)
    (prime_not_dvd_radicand negative p (Fact.out : p.Prime) hp2)
  have hρ := rootcount_quadratic_eq_cardSqrts (radicand negative) (p ^ k)
  have hcast := congrArg (fun n : ℕ ↦ (n : ℝ)) (hρ.trans hcard)
  change (if p ^ k = 0 then 0 else (Nat.card {r : ZMod (p ^ k) //
      (((X ^ 2 - C (radicand negative) : ℤ[X]).map
        (Int.castRingHom (ZMod (p ^ k))))).IsRoot r} : ℝ)) = _
  rw [if_neg (pow_ne_zero k hpne)]
  simpa only [Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero] using hcast

lemma rho_quadratic_two (negative : Bool) : polynomialRootCoeff (quadratic negative) 2 = 1 := by
  have hρ := rootcount_quadratic_eq_cardSqrts (radicand negative) 2
  have h := QuadraticOrder.cardSqrts_two ((radicand negative : ℤ) : ZMod 2)
  have hnat := hρ.trans h
  change (Nat.card {r : ZMod 2 //
      (((X ^ 2 - C (radicand negative) : ℤ[X]).map
        (Int.castRingHom (ZMod 2)))).IsRoot r} : ℝ) = 1
  exact_mod_cast hnat

lemma no_quadratic_root_mod_four (negative : Bool) (x : ZMod 4) :
    ¬ ((quadratic negative).map (Int.castRingHom (ZMod 4))).IsRoot x := by
  have h : x ^ 2 - (radicand negative : ZMod 4) ≠ 0 := by
    cases negative <;> fin_cases x <;> decide
  simpa [quadratic, Polynomial.IsRoot] using h

lemma rho_quadratic_two_power (negative : Bool) (k : ℕ) (hk : 2 ≤ k) :
    polynomialRootCoeff (quadratic negative) (2 ^ k) = 0 := by
  classical
  let red : ZMod (2 ^ k) →+* ZMod 4 := ZMod.castHom (by
    change 2 ^ 2 ∣ 2 ^ k
    exact pow_dvd_pow _ hk) (ZMod 4)
  have hempty : IsEmpty {r : ZMod (2 ^ k) //
      (((quadratic negative).map (Int.castRingHom (ZMod (2 ^ k))))).IsRoot r} := by
    constructor
    intro r
    have h := int_poly_eval_natural (quadratic negative) red r.1
    have hz : (((quadratic negative).map (Int.castRingHom (ZMod (2 ^ k))))).eval r.1 = 0 := r.2
    rw [hz, map_zero] at h
    exact no_quadratic_root_mod_four negative (red r.1) h.symm
  change (if 2 ^ k = 0 then 0 else (Nat.card {r : ZMod (2 ^ k) //
      (((quadratic negative).map (Int.castRingHom (ZMod (2 ^ k))))).IsRoot r} : ℝ)) = 0
  rw [if_neg (pow_ne_zero k (by decide : 2 ≠ 0))]
  have hcard : Nat.card {r : ZMod (2 ^ k) //
      (((quadratic negative).map (Int.castRingHom (ZMod (2 ^ k))))).IsRoot r} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl hempty)
  rw [hcard]
  norm_num

/-- The exact multiplicative identity `ρ = μ² * χ` for both signs of 2. -/
theorem rootCoeff_eq_squarefree_mul_chi8 (negative : Bool) :
    polynomialRootCoeff (quadratic negative) = squarefreeCoeff * chi8 negative := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (polynomialRootCoeff_multiplicative _) _
    (squarefreeCoeff_multiplicative.mul (chi8_multiplicative negative))).2
  intro p k hp
  let : Fact p.Prime := ⟨hp⟩
  cases k with
  | zero => simp [polynomialRootCoeff_one, squarefreeCoeff_one, chi8_one]
  | succ k =>
    rw [squarefree_convolution_prime_pow_succ (chi8 negative) p k hp]
    by_cases hp2 : p = 2
    · subst p
      cases k with
      | zero => simp [rho_quadratic_two, chi8_two, chi8_one]
      | succ k =>
        rw [rho_quadratic_two_power negative (k + 2) (by omega)]
        simp [chi8_pow, chi8_two]
    · rw [rho_quadratic_odd_prime_power negative p hp2 (k + 1) (by omega)]
      rcases chi8_prime_odd_cases negative p hp2 with hc | hc
      · have hleg : legendreSym p (radicand negative) = 1 := by
          rw [legendre_radicand_eq negative p hp2]
          have hc' := hc
          rw [chi8_apply] at hc'
          exact_mod_cast hc'
        norm_num [hleg, chi8_pow, hc]
      · have hleg : legendreSym p (radicand negative) = -1 := by
          rw [legendre_radicand_eq negative p hp2]
          have hc' := hc
          rw [chi8_apply] at hc'
          exact_mod_cast hc'
        rw [hleg, if_neg (by norm_num : (-1 : ℤ) ≠ 1),
          chi8_pow negative p (k + 1), chi8_pow negative p k, hc, pow_succ]
        ring

/-- The form suited to transferring the mean of `ζχ` using the already
absolutely summable square-supported Möbius correction. -/
theorem rootCoeff_eq_squareMoebius_mul_chi8_zeta (negative : Bool) :
    polynomialRootCoeff (quadratic negative) =
      squareMoebius * (chi8 negative * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
  rw [rootCoeff_eq_squarefree_mul_chi8, squarefree_eq_squareMoebius_mul_zeta]
  ring

#print axioms rootCoeff_eq_squarefree_mul_chi8
#print axioms rootCoeff_eq_squareMoebius_mul_chi8_zeta
end Erdos975EightArithmetic
