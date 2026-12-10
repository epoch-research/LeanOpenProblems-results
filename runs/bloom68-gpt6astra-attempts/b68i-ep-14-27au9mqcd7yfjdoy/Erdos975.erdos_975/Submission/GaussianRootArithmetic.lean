import Submission.RootArithmetic

/-!
# The root-count function for `X² + 1`

This file identifies the integer-divisibility root count with the Dirichlet
convolution of the squarefree indicator and the nontrivial character modulo
four. In particular the singular prime `2` is treated explicitly, not omitted.
-/

noncomputable section

open Finset Polynomial ZMod
open scoped ArithmeticFunction.Moebius

namespace Erdos975.PolynomialRootMean

open PolynomialCongruences RootArithmetic ArithmeticFunction

/-- The polynomial defining the Gaussian integers. -/
def gaussianPolynomial : Polynomial ℤ := X ^ 2 + 1

@[simp] theorem gaussianPolynomial_eval {R : Type*} [CommRing R] (x : R) :
    (gaussianPolynomial.map (Int.castRingHom R)).eval x = x ^ 2 + 1 := by
  simp [gaussianPolynomial]

/-- The nontrivial character modulo four, as an arithmetic function. -/
def chiFour : ArithmeticFunction ℤ :=
  ⟨fun n => χ₄ (n : ZMod 4), by rfl⟩

@[simp] theorem chiFour_apply (n : ℕ) : chiFour n = χ₄ (n : ZMod 4) := rfl

@[simp] theorem chiFour_one : chiFour 1 = 1 := rfl
@[simp] theorem chiFour_two : chiFour 2 = 0 := rfl

theorem chiFour_mul (m n : ℕ) : chiFour (m * n) = chiFour m * chiFour n := by
  simp only [chiFour_apply, Nat.cast_mul, map_mul]

theorem chiFour_pow (p k : ℕ) : chiFour (p ^ k) = chiFour p ^ k := by
  simp only [chiFour_apply, Nat.cast_pow, map_pow]

theorem chiFour_isMultiplicative : chiFour.IsMultiplicative :=
  ⟨rfl, fun {m n} _ => chiFour_mul m n⟩

/-- The squarefree indicator, expressed as the pointwise square of Möbius. -/
def squarefreeIndicator : ArithmeticFunction ℤ := ArithmeticFunction.pmul μ μ

@[simp] theorem squarefreeIndicator_apply (n : ℕ) :
    squarefreeIndicator n = μ n ^ 2 := by
  simp [squarefreeIndicator, pow_two]

theorem squarefreeIndicator_isMultiplicative : squarefreeIndicator.IsMultiplicative :=
  isMultiplicative_moebius.pmul isMultiplicative_moebius

/-- The root count, packaged as a multiplicative arithmetic function. -/
def gaussianRoots : ArithmeticFunction ℤ :=
  ⟨fun n => (rootCount gaussianPolynomial n : ℤ), by simp⟩

@[simp] theorem gaussianRoots_apply (n : ℕ) :
    gaussianRoots n = (rootCount gaussianPolynomial n : ℤ) := rfl

theorem gaussianRoots_isMultiplicative : gaussianRoots.IsMultiplicative := by
  refine ⟨by simp, fun {m n} h => ?_⟩
  simp only [gaussianRoots_apply, rootCount_mul_coprime _ h, Nat.cast_mul]

/-- At an odd prime the root count is `1 + χ₄(p)`. -/
theorem gaussianRoots_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    gaussianRoots p = chiFour p + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [gaussianRoots_apply, rootCount_eq_card_filter_zmod]
  have hset : (univ.filter fun x : ZMod p =>
      (gaussianPolynomial.map (Int.castRingHom (ZMod p))).eval x = 0) =
      {x : ZMod p | x ^ 2 = (-1 : ℤ)}.toFinset := by
    ext x
    simp [add_eq_zero_iff_eq_neg]
  rw [hset, legendreSym.card_sqrts p h2, legendreSym.at_neg_one h2, chiFour_apply]

/-- Every root at an odd prime is simple. -/
theorem gaussian_hasSimpleRootsMod {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    HasSimpleRootsMod gaussianPolynomial p := by
  let : Fact p.Prime := ⟨hp⟩
  apply (hasSimpleRootsMod_iff _ _).mpr
  intro a ha
  simp only [gaussianPolynomial_eval] at ha
  have ha0 : a ≠ 0 := by
    intro hz
    simp [hz] at ha
  have ht : (2 : ZMod p) ≠ 0 := by
    exact (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr
      (fun h => h2 (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two |>.mp h))
  simpa [gaussianPolynomial, derivative_pow, derivative_X, pow_one] using mul_ne_zero ht ha0

theorem gaussianRoots_odd_prime_pow {p k : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hk : 0 < k) : gaussianRoots (p ^ k) = chiFour p + 1 := by
  rw [gaussianRoots_apply, rootCount_prime_pow_eq _ hp (gaussian_hasSimpleRootsMod hp h2) hk]
  exact gaussianRoots_prime hp h2

@[simp] theorem gaussianRoots_two : gaussianRoots 2 = 1 := by
  norm_num [gaussianRoots, rootCount, gaussianPolynomial, Finset.range_add_one, Finset.filter_insert]

/-- There are no roots modulo a multiple of four. -/
theorem gaussianRoots_eq_zero_of_four_dvd {n : ℕ} (h4 : 4 ∣ n) : gaussianRoots n = 0 := by
  rw [gaussianRoots_apply]
  suffices rootCount gaussianPolynomial n = 0 by simp [this]
  rw [rootCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ hr
  have h : (4 : ℤ) ∣ (r : ℤ) ^ 2 + 1 := by
    exact (by exact_mod_cast h4 : (4 : ℤ) ∣ n).trans
      (by simpa [gaussianPolynomial] using hr)
  have hz : (r : ZMod 4) ^ 2 + 1 = 0 := by
    simpa only [Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_one] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((r : ℤ) ^ 2 + 1) 4).mpr h
  have : ∀ x : ZMod 4, x ^ 2 + 1 ≠ 0 := by decide
  exact this _ hz

theorem gaussianRoots_two_pow {k : ℕ} (hk : 2 ≤ k) : gaussianRoots (2 ^ k) = 0 :=
  gaussianRoots_eq_zero_of_four_dvd (by
    change 2 ^ 2 ∣ 2 ^ k
    exact pow_dvd_pow 2 hk)

/-- Only the first two local coefficients of the squarefree indicator survive. -/
theorem squarefreeIndicator_prime_pow {p k : ℕ} (hp : p.Prime) :
    squarefreeIndicator (p ^ k) = if k ≤ 1 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [squarefreeIndicator_apply, moebius_apply_prime_pow hp hk]
    split_ifs <;> norm_num at * <;> omega

/-- The convolution at a positive prime power has only two terms. -/
theorem squarefreeIndicator_mul_chiFour_prime_pow {p k : ℕ} (hp : p.Prime) :
    (squarefreeIndicator * chiFour) (p ^ (k + 1)) =
      chiFour p ^ (k + 1) + chiFour p ^ k := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => squarefreeIndicator a * chiFour b),
    Nat.sum_divisors_prime_pow hp]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : (∑ i ∈ range k,
      squarefreeIndicator (p ^ (i + 1 + 1)) *
        chiFour (p ^ (k + 1) / p ^ (i + 1 + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [squarefreeIndicator_prime_pow hp, if_neg (by omega), zero_mul]
  rw [hz]
  simp only [zero_add, pow_zero, Nat.div_one, pow_one,
    squarefreeIndicator_apply, moebius_apply_prime hp, moebius_apply_one]
  norm_num only [neg_one_sq, one_pow, one_mul]
  rw [pow_succ, Nat.mul_div_left _ hp.pos, chiFour_pow, chiFour_mul, chiFour_pow, pow_succ]
  ring

/-- The exact identity `ρ_{X²+1} = μ² * χ₄`, including at zero and at powers of two. -/
theorem gaussianRoots_eq_squarefreeIndicator_mul_chiFour :
    gaussianRoots = squarefreeIndicator * chiFour := by
  apply (gaussianRoots_isMultiplicative.eq_iff_eq_on_prime_powers gaussianRoots
    (squarefreeIndicator * chiFour)
    (squarefreeIndicator_isMultiplicative.mul chiFour_isMultiplicative)).mpr
  intro p k hp
  rcases k with _ | k
  · simp [gaussianRoots_isMultiplicative.map_one,
      (squarefreeIndicator_isMultiplicative.mul chiFour_isMultiplicative).map_one]
  rw [squarefreeIndicator_mul_chiFour_prime_pow hp]
  by_cases h2 : p = 2
  · subst p
    rcases k with _ | k
    · simpa only [Nat.zero_add, pow_one, pow_zero, chiFour_two, zero_add] using gaussianRoots_two
    · rw [gaussianRoots_two_pow (by omega)]
      simp
  · rw [gaussianRoots_odd_prime_pow hp h2 (Nat.succ_pos _)]
    have hχ : chiFour p = 1 ∨ chiFour p = -1 := by
      rw [chiFour_apply, χ₄_nat_eq_if_mod_four,
        if_neg (by have := hp.mod_two_eq_one_iff_ne_two.mpr h2; omega)]
      split_ifs <;> simp
    rcases hχ with hχ | hχ
    · simp [hχ]
    · rw [hχ, pow_succ]
      ring

end Erdos975.PolynomialRootMean
