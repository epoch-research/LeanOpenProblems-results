import Submission.RootArithmetic

/-!
# Uniform bounds for roots modulo prime powers

An integral Bézout identity for `f` and `f.derivative` controls the separation of
roots modulo prime powers. At primes not dividing its nonzero constant, reduction
to roots modulo the prime is injective. At every prime there is a bound independent
of the exponent, including the finitely many primes dividing the constant.

Only uniqueness estimates are used; existence of Hensel lifts is not needed.
-/

open Polynomial

namespace Erdos975

noncomputable section

/-- Clear the denominators in a rational separability Bézout identity. -/
theorem exists_int_polynomial_bezout_of_separable (f : Polynomial ℤ)
    (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ (D : ℤ) (U V : Polynomial ℤ), D ≠ 0 ∧
      U * f + V * f.derivative = Polynomial.C D := by
  obtain ⟨a, b, hab⟩ := (Polynomial.separable_def' _).mp hf
  obtain ⟨c, hc, ha⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) a
  obtain ⟨d, hd, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) b
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at ha hb
  change (IsLocalization.integerNormalization (nonZeroDivisors ℤ) a).map
    (Int.castRingHom ℚ) = Polynomial.C (c : ℚ) * a at ha
  change (IsLocalization.integerNormalization (nonZeroDivisors ℤ) b).map
    (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * b at hb
  refine ⟨c * d,
    Polynomial.C d * IsLocalization.integerNormalization (nonZeroDivisors ℤ) a,
    Polynomial.C c * IsLocalization.integerNormalization (nonZeroDivisors ℤ) b,
    mul_ne_zero (nonZeroDivisors.ne_zero hc) (nonZeroDivisors.ne_zero hd), ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.derivative_map, ha, hb, Int.coe_castRingHom]
  calc
    _ = Polynomial.C (c : ℚ) * Polynomial.C (d : ℚ) *
        (a * f.map (Int.castRingHom ℚ) +
          b * (f.map (Int.castRingHom ℚ)).derivative) := by ring
    _ = _ := by rw [hab]; simp

/-- A nonconstant irreducible integer polynomial admits an integral Bézout
identity with its derivative and a nonzero constant on the right. -/
theorem exists_int_polynomial_bezout_of_irreducible (f : Polynomial ℤ)
    (hf : Irreducible f) (hdeg : 0 < f.natDegree) :
    ∃ (D : ℤ) (U V : Polynomial ℤ), D ≠ 0 ∧
      U * f + V * f.derivative = Polynomial.C D := by
  apply exists_int_polynomial_bezout_of_separable
  exact ((Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (hf.isPrimitive (Nat.ne_of_gt hdeg))).mp hf).separable

/-- Taylor's formula, in the factored form used for root separation. -/
lemma polynomial_eval_sub_eq_sub_mul (f : Polynomial ℤ) (r s : ℤ) :
    ∃ c : ℤ, f.eval s - f.eval r =
      (s - r) * (f.derivative.eval r + c * (s - r)) := by
  obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add f r (s - r)
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hc
  linear_combination -hc

/-- A bounded power of a prime in the second factor can absorb only that many
powers from a divisibility of a product. -/
lemma int_prime_pow_dvd_of_dvd_mul_of_not_dvd {p k e : ℕ} (hp : p.Prime)
    {a b : ℤ} (hab : (p : ℤ) ^ k ∣ a * b)
    (hb : ¬ (p : ℤ) ^ (e + 1) ∣ b) : (p : ℤ) ^ (k - e) ∣ a := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases ha : a = 0
  · simp [ha]
  have hb0 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  have hvalb : padicValInt p b ≤ e := by
    have := (padicValInt_dvd_iff (p := p) (e + 1) b).not.mp hb
    omega
  have hvalab : k ≤ padicValInt p a + padicValInt p b := by
    have := ((padicValInt_dvd_iff (p := p) k (a * b)).mp hab).resolve_left
      (mul_ne_zero ha hb0)
    rwa [padicValInt.mul ha hb0] at this
  exact (padicValInt_dvd_iff (p := p) (k - e) a).mpr (Or.inr (by omega))

/-- At a root modulo a sufficiently high prime power, the Bézout constant
bounds the divisibility of the derivative. -/
lemma polynomial_root_derivative_not_dvd (f U V : Polynomial ℤ) (D : ℤ)
    (hbez : U * f + V * f.derivative = Polynomial.C D)
    {p k e : ℕ} (hD : ¬ (p : ℤ) ^ (e + 1) ∣ D) (hk : e < k)
    {r : ℤ} (hr : (p : ℤ) ^ k ∣ f.eval r) :
    ¬ (p : ℤ) ^ (e + 1) ∣ f.derivative.eval r := by
  intro hder
  apply hD
  have hroot : (p : ℤ) ^ (e + 1) ∣ f.eval r :=
    (pow_dvd_pow (p : ℤ) (by omega : e + 1 ≤ k)).trans hr
  have hev := congrArg (fun g : Polynomial ℤ ↦ g.eval r) hbez
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
  rw [← hev]
  exact dvd_add (dvd_mul_of_dvd_right hroot _) (dvd_mul_of_dvd_right hder _)

/-- Roots in the same class modulo `p^(e+1)` agree modulo `p^(k-e)`.
This is a uniqueness statement, not an existence statement for lifts. -/
theorem polynomial_root_prime_power_separation (f U V : Polynomial ℤ) (D : ℤ)
    (hbez : U * f + V * f.derivative = Polynomial.C D)
    {p k e : ℕ} (hp : p.Prime) (hD : ¬ (p : ℤ) ^ (e + 1) ∣ D) (hk : e < k)
    {r s : ℤ} (hr : (p : ℤ) ^ k ∣ f.eval r) (hs : (p : ℤ) ^ k ∣ f.eval s)
    (hrs : (p : ℤ) ^ (e + 1) ∣ s - r) :
    (p : ℤ) ^ (k - e) ∣ s - r := by
  obtain ⟨c, hc⟩ := polynomial_eval_sub_eq_sub_mul f r s
  have hprod : (p : ℤ) ^ k ∣ (s - r) * (f.derivative.eval r + c * (s - r)) := by
    rw [← hc]
    exact dvd_sub hs hr
  apply int_prime_pow_dvd_of_dvd_mul_of_not_dvd hp hprod
  intro hfactor
  apply polynomial_root_derivative_not_dvd f U V D hbez hD hk hr
  have := dvd_sub hfactor (dvd_mul_of_dvd_right hrs c)
  simpa only [add_sub_cancel_right] using this

/-- Reducing an integer representative preserves a polynomial congruence at
any divisor of its modulus. -/
lemma polynomialDivisibility_mod_of_dvd (f : Polynomial ℤ) {d q n : ℕ}
    (hdq : d ∣ q) (hn : polynomialDivisibility f q n) :
    polynomialDivisibility f d (n % d) := by
  change (d : ℤ) ∣ f.eval ((n % d : ℕ) : ℤ)
  have hdn : (d : ℤ) ∣ f.eval (n : ℤ) :=
    (show (d : ℤ) ∣ (q : ℤ) by exact_mod_cast hdq).trans hn
  have hdiff : (d : ℤ) ∣ f.eval (n : ℤ) - f.eval ((n % d : ℕ) : ℤ) := by
    apply dvd_trans _ (Polynomial.sub_dvd_eval_sub (n : ℤ) ((n % d : ℕ) : ℤ) f)
    exact Nat.modEq_iff_dvd.mp (show n % d ≡ n [MOD d] by simp [Nat.ModEq])
  simpa only [sub_sub_cancel] using dvd_sub hdn hdiff

/-- The reduction polynomial cannot vanish when the modulus does not divide
the constant in a Bézout identity with the derivative. -/
lemma polynomial_map_ne_zero_of_bezout (f U V : Polynomial ℤ) (D : ℤ)
    (hbez : U * f + V * f.derivative = Polynomial.C D)
    {q : ℕ} (hD : ¬ (q : ℤ) ∣ D) : f.map (Int.castRingHom (ZMod q)) ≠ 0 := by
  intro hzero
  have hzero' : f.derivative.map (Int.castRingHom (ZMod q)) = 0 := by
    rw [← Polynomial.derivative_map, hzero, Polynomial.derivative_zero]
  have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod q))) hbez
  have hc0 : Polynomial.C (D : ZMod q) = 0 := by
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      hzero, hzero', mul_zero, add_zero, Int.coe_castRingHom] using hmap.symm
  exact hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D q).mp (Polynomial.C_eq_zero.mp hc0))

/-- At a good prime, reduction of roots modulo `p^k` to roots modulo `p`
is injective, so no existence theorem for Hensel lifts is needed. -/
theorem residueCount_polynomial_prime_pow_le_prime_of_bezout
    (f U V : Polynomial ℤ) (D : ℤ)
    (hbez : U * f + V * f.derivative = Polynomial.C D)
    {p k : ℕ} (hp : p.Prime) (hD : ¬ (p : ℤ) ∣ D) (hk : 1 ≤ k) :
    residueCount (polynomialDivisibility f) (p ^ k) ≤
      residueCount (polynomialDivisibility f) p := by
  unfold residueCount
  apply Finset.card_le_card_of_injOn (fun n ↦ n % p)
  · intro n hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩
    exact polynomialDivisibility_mod_of_dvd f (dvd_pow_self p (by omega))
      (Finset.mem_filter.mp hn).2
  · intro r hr s hs hrs
    obtain ⟨hrlt, hrroot⟩ := Finset.mem_filter.mp hr
    obtain ⟨hslt, hsroot⟩ := Finset.mem_filter.mp hs
    have hcongr : (p : ℤ) ^ (0 + 1) ∣ (s : ℤ) - (r : ℤ) := by
      simpa only [zero_add, pow_one] using (Nat.modEq_iff_dvd.mp hrs)
    have hsep := polynomial_root_prime_power_separation f U V D hbez hp
      (k := k) (e := 0) (by simpa only [zero_add, pow_one] using hD) (by omega)
      (by simpa only [polynomialDivisibility, Nat.cast_pow] using hrroot)
      (by simpa only [polynomialDivisibility, Nat.cast_pow] using hsroot) hcongr
    have hmod : r ≡ s [MOD p ^ k] := Nat.modEq_iff_dvd.mpr (by simpa using hsep)
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hrlt),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hslt)] using hmod

/-- The degree bound at every positive power of a good prime, under an
explicit integral Bézout identity. -/
theorem residueCount_polynomial_prime_pow_le_natDegree_of_bezout
    (f U V : Polynomial ℤ) (D : ℤ)
    (hbez : U * f + V * f.derivative = Polynomial.C D)
    {p k : ℕ} (hp : p.Prime) (hD : ¬ (p : ℤ) ∣ D) (hk : 1 ≤ k) :
    residueCount (polynomialDivisibility f) (p ^ k) ≤ f.natDegree :=
  (residueCount_polynomial_prime_pow_le_prime_of_bezout f U V D hbez hp hD hk).trans
    (residueCount_polynomial_prime_le_natDegree f hp
      (polynomial_map_ne_zero_of_bezout f U V D hbez hD))

/-- A uniform bound at an arbitrary prime. The integer `e` only has to satisfy
`p^(e+1) ∤ D`; it need not be presented as a valuation.

For `k > e`, encode a root representative `n` by
`(n % p^(e+1), n / p^(k-e))`. Root separation makes this map injective, and
its target has `p^(e+1) * p^e` elements. -/
theorem residueCount_polynomial_prime_pow_le_of_bezout
    (f U V : Polynomial ℤ) (D : ℤ)
    (hbez : U * f + V * f.derivative = Polynomial.C D)
    {p e : ℕ} (hp : p.Prime) (hD : ¬ (p : ℤ) ^ (e + 1) ∣ D) (k : ℕ) :
    residueCount (polynomialDivisibility f) (p ^ k) ≤ p ^ (2 * e + 1) := by
  by_cases hk : k ≤ e
  · calc
      residueCount (polynomialDivisibility f) (p ^ k) ≤ p ^ k := by
        simpa only [residueCount, Finset.card_range] using
          Finset.card_filter_le (Finset.range (p ^ k)) (polynomialDivisibility f (p ^ k))
      _ ≤ p ^ (2 * e + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hek : e ≤ k := by omega
  have hpow : p ^ k = p ^ e * p ^ (k - e) := by
    rw [← pow_add, Nat.add_sub_of_le hek]
  calc
    residueCount (polynomialDivisibility f) (p ^ k) ≤
        ((Finset.range (p ^ (e + 1))).product (Finset.range (p ^ e))).card := by
      unfold residueCount
      apply Finset.card_le_card_of_injOn (fun n ↦ (n % p ^ (e + 1), n / p ^ (k - e)))
      · intro n hn
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)),
          Finset.mem_range.mpr ?_⟩
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← hpow]
        exact Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      · intro r hr s hs hrs
        have hlow : r % p ^ (e + 1) = s % p ^ (e + 1) := congrArg Prod.fst hrs
        have hquot : r / p ^ (k - e) = s / p ^ (k - e) := congrArg Prod.snd hrs
        have hsep := polynomial_root_prime_power_separation f U V D hbez hp hD
          (k := k) (by omega)
          (by simpa only [polynomialDivisibility, Nat.cast_pow] using (Finset.mem_filter.mp hr).2)
          (by simpa only [polynomialDivisibility, Nat.cast_pow] using (Finset.mem_filter.mp hs).2)
          (by simpa only [Nat.cast_pow] using (Nat.modEq_iff_dvd.mp hlow))
        have hmod : r % p ^ (k - e) = s % p ^ (k - e) :=
          Nat.modEq_iff_dvd.mpr (by simpa only [Nat.cast_pow] using hsep)
        calc
          r = r % p ^ (k - e) + p ^ (k - e) * (r / p ^ (k - e)) :=
            (Nat.mod_add_div _ _).symm
          _ = s % p ^ (k - e) + p ^ (k - e) * (s / p ^ (k - e)) := by rw [hmod, hquot]
          _ = s := Nat.mod_add_div _ _
    _ = p ^ (2 * e + 1) := by
      rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_range, Finset.card_range, ← pow_add]
      congr 1
      omega

/-- The explicit coarse bound `p^(2*v_p(D)+1)`, valid also at bad primes and
at exponent zero. -/
theorem residueCount_polynomial_prime_pow_le_padicValInt_of_bezout
    (f U V : Polynomial ℤ) (D : ℤ)
    (hbez : U * f + V * f.derivative = Polynomial.C D) (hD : D ≠ 0)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    residueCount (polynomialDivisibility f) (p ^ k) ≤
      p ^ (2 * padicValInt p D + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  apply residueCount_polynomial_prime_pow_le_of_bezout f U V D hbez hp _ k
  rw [padicValInt_dvd_iff, or_iff_right hD]
  omega

/-- A single nonzero integer controls both the good-prime degree bound and
the uniform bounds at all primes, for any polynomial separable over `ℚ`. -/
theorem exists_residueCount_prime_power_bounds_of_separable (f : Polynomial ℤ)
    (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ D : ℤ, D ≠ 0 ∧
      (∀ (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ D → ∀ (k : ℕ), 1 ≤ k →
        residueCount (polynomialDivisibility f) (p ^ k) ≤ f.natDegree) ∧
      (∀ (p : ℕ), p.Prime → ∀ (k : ℕ),
        residueCount (polynomialDivisibility f) (p ^ k) ≤
          p ^ (2 * padicValInt p D + 1)) := by
  obtain ⟨D, U, V, hD, hbez⟩ := exists_int_polynomial_bezout_of_separable f hf
  refine ⟨D, hD, ?_, ?_⟩
  · intro p hp hpD k hk
    exact residueCount_polynomial_prime_pow_le_natDegree_of_bezout f U V D hbez hp hpD hk
  · intro p hp k
    exact residueCount_polynomial_prime_pow_le_padicValInt_of_bezout f U V D hbez hD hp k

/-- Prime-power root bounds for a nonconstant irreducible integer polynomial.
The good-prime degree estimate holds for positive exponents, and the second
estimate is uniform in *all* exponents at each fixed prime, including bad primes. -/
theorem exists_residueCount_prime_power_bounds (f : Polynomial ℤ)
    (hf : Irreducible f) (hdeg : 0 < f.natDegree) :
    ∃ D : ℤ, D ≠ 0 ∧
      (∀ (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ D → ∀ (k : ℕ), 1 ≤ k →
        residueCount (polynomialDivisibility f) (p ^ k) ≤ f.natDegree) ∧
      (∀ (p : ℕ), p.Prime → ∀ (k : ℕ),
        residueCount (polynomialDivisibility f) (p ^ k) ≤
          p ^ (2 * padicValInt p D + 1)) := by
  apply exists_residueCount_prime_power_bounds_of_separable
  exact ((Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (hf.isPrimitive (Nat.ne_of_gt hdeg))).mp hf).separable

/-- In particular, the root counts at powers of each fixed prime form a
bounded sequence of natural numbers. No good-prime assumption is imposed. -/
theorem residueCount_polynomial_prime_pow_bounded (f : Polynomial ℤ)
    (hf : Irreducible f) (hdeg : 0 < f.natDegree) {p : ℕ} (hp : p.Prime) :
    ∃ C : ℕ, ∀ k : ℕ, residueCount (polynomialDivisibility f) (p ^ k) ≤ C := by
  obtain ⟨D, _, _, hbound⟩ := exists_residueCount_prime_power_bounds f hf hdeg
  exact ⟨p ^ (2 * padicValInt p D + 1), hbound p hp⟩

end

end Erdos975
