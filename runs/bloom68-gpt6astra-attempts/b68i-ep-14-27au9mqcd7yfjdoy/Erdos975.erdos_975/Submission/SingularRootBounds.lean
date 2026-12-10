import Submission.RootArithmetic

/-!
# Uniform root bounds at a fixed prime, including singular primes

For a positive-degree integer polynomial with nonzero derivative resultant `R`,
we prove `rootCount f (p^k) ≤ p^(2*v+1)` for every `k`, where
`v = padicValInt p R`. The prime `p` need not be a good prime for `f`.

The proof uses the integral Bézout identity for the resultant, the quadratic
Taylor remainder, and an injection between finite sets of representatives.
It does not use a root-mean asymptotic or the statement in `Submission.Spec`.
-/

open Finset

namespace Erdos975.SingularRootBounds

open PolynomialCongruences RootArithmetic

/-- Removing a factor of valuation at most `v` loses at most `v` powers of `p`.
This divisibility formulation also allows the other factor to be zero. -/
theorem prime_pow_dvd_left_of_not_dvd_right {p k v : ℕ} (hp : p.Prime)
    {a b : ℤ} (hb : ¬ (p : ℤ) ^ (v + 1) ∣ b)
    (hab : (p : ℤ) ^ k ∣ a * b) : (p : ℤ) ^ (k - v) ∣ a := by
  by_cases hk : k ≤ v
  · simp [Nat.sub_eq_zero_of_le hk]
  by_contra ha
  have he₁ : k - v - 1 + 1 = k - v := by omega
  have he₂ : k - v - 1 + v + 1 = k := by omega
  have hnot := finiteMultiplicity_mul_aux (Nat.prime_iff_prime_int.mp hp)
    (n := k - v - 1) (m := v) (a := a) (b := b)
    (by simpa only [he₁] using ha) hb
  exact hnot (by simpa only [he₂] using hab)

/-- Two roots which agree modulo `p^(v+1)` agree modulo `p^(k-v)`, provided
one derivative is not divisible by `p^(v+1)`. -/
theorem prime_pow_dvd_sub_of_derivative_bound (f : Polynomial ℤ)
    {p k v : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : (p : ℤ) ^ k ∣ f.eval a) (hb : (p : ℤ) ^ k ∣ f.eval b)
    (hab : (p : ℤ) ^ (v + 1) ∣ b - a)
    (hd : ¬ (p : ℤ) ^ (v + 1) ∣ f.derivative.eval a) :
    (p : ℤ) ^ (k - v) ∣ b - a := by
  obtain ⟨c, hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add a (b - a)
  have heq : (b - a) * (c * (b - a) + f.derivative.eval a) =
      f.eval b - f.eval a := by
    rw [add_sub_cancel] at hc
    linear_combination hc
  have hfactor : ¬ (p : ℤ) ^ (v + 1) ∣ c * (b - a) + f.derivative.eval a := by
    intro h
    apply hd
    simpa only [add_sub_cancel_left] using dvd_sub h (dvd_mul_of_dvd_right hab c)
  apply prime_pow_dvd_left_of_not_dvd_right hp hfactor
  rw [heq]
  exact dvd_sub hb ha

/-- A uniform bound from a bound on derivative valuations at sufficiently accurate
roots. The exponent `k = 0` is included. No separability hypothesis is needed here. -/
theorem rootCount_prime_pow_le_of_derivative_bound (f : Polynomial ℤ)
    {p v : ℕ} (hp : p.Prime)
    (hd : ∀ a : ℤ, (p : ℤ) ^ (v + 1) ∣ f.eval a →
      ¬ (p : ℤ) ^ (v + 1) ∣ f.derivative.eval a)
    (k : ℕ) : rootCount f (p ^ k) ≤ p ^ (2 * v + 1) := by
  by_cases hk : k ≤ 2 * v + 1
  · exact (rootCount_le f (p ^ k)).trans (Nat.pow_le_pow_right hp.pos hk)
  have hv : v ≤ k := by omega
  have hv₁ : v + 1 ≤ k := by omega
  calc
    rootCount f (p ^ k) ≤ ((range (p ^ (v + 1))) ×ˢ (range (p ^ v))).card := by
      unfold rootCount
      apply card_le_card_of_injOn (fun a : ℕ => (a % p ^ (v + 1), a / p ^ (k - v)))
      · intro a ha
        have ha_lt : a < p ^ k := mem_range.mp (mem_filter.mp ha).1
        apply mem_product.mpr
        constructor
        · exact mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _))
        · apply mem_range.mpr
          rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
          simpa only [← pow_add, Nat.add_sub_of_le hv] using ha_lt
      · intro a ha b hb hab
        have ha_root : (p : ℤ) ^ k ∣ f.eval (a : ℤ) := by
          simpa only [Nat.cast_pow] using (mem_filter.mp ha).2
        have hb_root : (p : ℤ) ^ k ∣ f.eval (b : ℤ) := by
          simpa only [Nat.cast_pow] using (mem_filter.mp hb).2
        have hab_low : (p : ℤ) ^ (v + 1) ∣ (b : ℤ) - a := by
          rw [← Nat.cast_pow]
          exact Nat.modEq_iff_dvd.mp (congrArg Prod.fst hab)
        have hd_a := hd (a : ℤ) ((pow_dvd_pow (p : ℤ) hv₁).trans ha_root)
        have hab_high := prime_pow_dvd_sub_of_derivative_bound f hp
          ha_root hb_root hab_low hd_a
        have hrem : a % p ^ (k - v) = b % p ^ (k - v) := by
          apply Nat.modEq_iff_dvd.mpr
          simpa only [Nat.cast_pow] using hab_high
        have hquot : a / p ^ (k - v) = b / p ^ (k - v) := congrArg Prod.snd hab
        calc
          a = a % p ^ (k - v) + p ^ (k - v) * (a / p ^ (k - v)) :=
            (Nat.mod_add_div _ _).symm
          _ = b % p ^ (k - v) + p ^ (k - v) * (b / p ^ (k - v)) := by
            rw [hrem, hquot]
          _ = b := Nat.mod_add_div _ _
    _ = p ^ (2 * v + 1) := by
      rw [card_product, card_range, card_range, ← pow_add]
      congr 1
      omega

/-- The integral resultant identity supplies the derivative bound. This form only
needs an exponent `v` for which the next power of `p` does not divide the resultant. -/
theorem rootCount_prime_pow_le_of_not_dvd_resultant (f : Polynomial ℤ)
    (hdeg : 0 < f.natDegree) {p v : ℕ} (hp : p.Prime)
    (hr : ¬ (p : ℤ) ^ (v + 1) ∣ f.resultant f.derivative)
    (k : ℕ) : rootCount f (p ^ k) ≤ p ^ (2 * v + 1) := by
  refine rootCount_prime_pow_le_of_derivative_bound f hp ?_ k
  have hs := hasSimpleRootsMod_of_not_dvd_resultant f (p ^ (v + 1)) hdeg
    (by simpa only [Nat.cast_pow, Polynomial.natDegree_derivative] using hr)
  simpa only [HasSimpleRootsMod, Nat.cast_pow] using hs

/-- An explicit uniform bound at every prime, including primes dividing the
resultant. Here `v` is the valuation of the nonzero derivative resultant. -/
theorem rootCount_prime_pow_le_resultant_bound (f : Polynomial ℤ)
    (hdeg : 0 < f.natDegree) {p : ℕ} (hp : p.Prime)
    (hr : f.resultant f.derivative ≠ 0) (k : ℕ) :
    rootCount f (p ^ k) ≤ p ^ (2 * padicValInt p (f.resultant f.derivative) + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  apply rootCount_prime_pow_le_of_not_dvd_resultant f hdeg hp _ k
  intro h
  apply pow_succ_padicValNat_not_dvd (p := p) (Int.natAbs_ne_zero.mpr hr)
  apply Int.natCast_dvd.mp
  simpa only [Nat.cast_pow, padicValInt] using h

/-- For a fixed prime, a positive-degree polynomial with nonzero derivative
resultant has a root count bounded uniformly over all positive prime powers. -/
theorem rootCount_prime_pow_uniform_of_nonzero_resultant (f : Polynomial ℤ)
    (hdeg : 0 < f.natDegree) {p : ℕ} (hp : p.Prime)
    (hr : f.resultant f.derivative ≠ 0) :
    ∃ C : ℕ, ∀ k : ℕ, 0 < k → rootCount f (p ^ k) ≤ C := by
  exact ⟨p ^ (2 * padicValInt p (f.resultant f.derivative) + 1),
    fun k _ => rootCount_prime_pow_le_resultant_bound f hdeg hp hr k⟩

/-- Nonzero constant polynomials also have a uniform bound. Above the valuation
of the constant there are no roots at all. -/
theorem rootCount_C_prime_pow_le (c : ℤ) (hc : c ≠ 0)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    rootCount (Polynomial.C c) (p ^ k) ≤ p ^ padicValInt p c := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hk : k ≤ padicValInt p c
  · exact (rootCount_le (Polynomial.C c) (p ^ k)).trans
      (Nat.pow_le_pow_right hp.pos hk)
  have hnot : ¬ (p : ℤ) ^ k ∣ c := by
    intro h
    apply hk
    apply (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hc)).mp
    apply Int.natCast_dvd.mp
    simpa only [Nat.cast_pow] using h
  have hcount : rootCount (Polynomial.C c) (p ^ k) = 0 := by
    simp [rootCount, hnot]
  rw [hcount]
  exact Nat.zero_le _

/-- Rational separability implies that the integer derivative resultant is nonzero.
No assumption on the reduction modulo the chosen prime is involved. -/
theorem resultant_derivative_ne_zero_of_separable_rat (f : Polynomial ℤ)
    (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    f.resultant f.derivative ≠ 0 := by
  have hφ : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hr := Polynomial.resultant_ne_zero (f.map (Int.castRingHom ℚ))
    (f.map (Int.castRingHom ℚ)).derivative hf
  intro hz
  apply hr
  rw [Polynomial.derivative_map]
  simp only [Polynomial.natDegree_map_eq_of_injective hφ]
  rw [Polynomial.resultant_map_map, hz, map_zero]

/-- Every integer polynomial separable over `ℚ` has a uniform root bound at each
fixed prime. This includes nonzero constants and all bad primes. -/
theorem rootCount_prime_pow_uniform_of_separable_rat (f : Polynomial ℤ)
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {p : ℕ} (hp : p.Prime) :
    ∃ C : ℕ, ∀ k : ℕ, 0 < k → rootCount f (p ^ k) ≤ C := by
  by_cases hdeg : f.natDegree = 0
  · have hf0 : f ≠ 0 := by
      intro hz
      apply hf.ne_zero
      simp [hz]
    have hc : f.coeff 0 ≠ 0 := by
      intro hz
      apply hf0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hz, Polynomial.C_0]
    refine ⟨p ^ padicValInt p (f.coeff 0), ?_⟩
    intro k _
    nth_rw 1 [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    exact rootCount_C_prime_pow_le (f.coeff 0) hc hp k
  · exact rootCount_prime_pow_uniform_of_nonzero_resultant f (Nat.pos_of_ne_zero hdeg)
      hp (resultant_derivative_ne_zero_of_separable_rat f hf)

/-- In particular, every positive-degree irreducible integer polynomial has a
uniform root bound at each prime, with no good-prime restriction. -/
theorem rootCount_prime_pow_uniform_of_irreducible (f : Polynomial ℤ)
    (hdeg : 0 < f.natDegree) (hf : Irreducible f) {p : ℕ} (hp : p.Prime) :
    ∃ C : ℕ, ∀ k : ℕ, 0 < k → rootCount f (p ^ k) ≤ C := by
  apply rootCount_prime_pow_uniform_of_separable_rat f _ hp
  exact ((Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (hf.isPrimitive hdeg.ne')).mp hf).separable

end Erdos975.SingularRootBounds
