import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Positive Dirichlet coefficients for the Landau–Siegel products

The characters in `fourProduct χ ψ η` retain their own moduli. The hypothesis on
`η` is equality with the pointwise product on natural inputs, not equality of
primitive associates. `productChar χ ψ` realizes this hypothesis modulo `q * r`,
including on nonunits. We use `χ ^ 2 = 1` for a real character (principal allowed).

The Dirichlet coefficients are `χ.zetaMul` and `fourCoeff χ ψ η`. Nonnegativity
here uses `ComplexOrder`: the coefficients are real as well as nonnegative.
-/

namespace SiegelPositive

open ArithmeticFunction
open scoped ComplexOrder

variable {q r t : ℕ}

section ProductCharacter

variable {R : Type*} [CommMonoidWithZero R]

/-- The pointwise product character on the product of the two levels. -/
noncomputable def productChar (χ : DirichletCharacter R q) (ψ : DirichletCharacter R r) :
    DirichletCharacter R (q * r) :=
  DirichletCharacter.changeLevel (q.dvd_mul_right r) χ *
    DirichletCharacter.changeLevel (r.dvd_mul_left q) ψ

/-- The equality holds at *all* natural inputs. Individually lifting a character
can introduce zeros, but the product already vanishes at every nonunit modulo `q*r`. -/
@[simp] theorem productChar_natCast (χ : DirichletCharacter R q) (ψ : DirichletCharacter R r)
    (n : ℕ) : productChar χ ψ n = χ n * ψ n := by
  by_cases h : n.Coprime (q * r)
  · have lift_eq {d : ℕ} (hd : d ∣ q * r) (ξ : DirichletCharacter R d) :
        DirichletCharacter.changeLevel hd ξ n = ξ n := by
      simpa only [Int.cast_natCast] using
        ξ.changeLevel_eq_cast_of_dvd' hd (Nat.isCoprime_iff_coprime.mpr h)
    rw [productChar, MulChar.mul_apply, lift_eq, lift_eq]
  · rw [(productChar χ ψ).map_nonunit ((ZMod.isUnit_iff_coprime ..).not.mpr h)]
    rcases not_and_or.mp (mt Nat.coprime_mul_iff_right.mpr h) with hq | hr
    · rw [χ.map_nonunit ((ZMod.isUnit_iff_coprime ..).not.mpr hq), zero_mul]
    · rw [ψ.map_nonunit ((ZMod.isUnit_iff_coprime ..).not.mpr hr), mul_zero]

theorem productChar_sq {χ : DirichletCharacter R q} {ψ : DirichletCharacter R r}
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) : productChar χ ψ ^ 2 = 1 := by
  simp only [productChar, mul_pow, ← map_pow, hχ, hψ, map_one, one_mul]

end ProductCharacter

/-- The group-theoretic hypothesis `χ ^ 2 = 1` says precisely that the values
of this complex Dirichlet character are real. -/
theorem sq_eq_one_iff_im_eq_zero (χ : DirichletCharacter ℂ q) :
    χ ^ 2 = 1 ↔ ∀ a, (χ a).im = 0 := by
  rw [← MulChar.isQuadratic_iff_sq_eq_one]
  constructor
  · intro h a
    rcases h a with ha | ha | ha <;> simp [ha]
  · intro h a
    by_cases ha : IsUnit a
    · have habs : |(χ a).re| = 1 := (Complex.abs_re_eq_norm.mpr (h a)).trans
          (by simpa using χ.unit_norm_eq_one ha.unit)
      rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp habs with hp | hm
      · exact .inr (.inl (Complex.ext (by simpa using hp) (by simpa using h a)))
      · exact .inr (.inr (Complex.ext (by simpa using hm) (by simpa using h a)))
    · exact .inl (χ.map_nonunit ha)

/-- The character as an arithmetic function (with the required value `0` at `0`). -/
noncomputable abbrev charCoeff {d : ℕ} (χ : DirichletCharacter ℂ d) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n : ℕ ↦ χ n)

/-- Dirichlet convolution of the four coefficient functions. -/
noncomputable def fourCoeff (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (η : DirichletCharacter ℂ t) : ArithmeticFunction ℂ :=
  χ.zetaMul * (charCoeff ψ * charCoeff η)

variable {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r} {η : DirichletCharacter ℂ t}

theorem isMultiplicative_fourCoeff (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (η : DirichletCharacter ℂ t) : (fourCoeff χ ψ η).IsMultiplicative :=
  χ.isMultiplicative_zetaMul.mul (ψ.isMultiplicative_toArithmeticFunction.mul
    η.isMultiplicative_toArithmeticFunction)

@[simp] theorem fourCoeff_one (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (η : DirichletCharacter ℂ t) : fourCoeff χ ψ η 1 = 1 :=
  (isMultiplicative_fourCoeff χ ψ η).map_one

private lemma conv_prime_pow (f g : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ i ∈ Finset.range (k + 1), f (p ^ i) * g (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Nat.pow_div (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hp.pos]

private lemma charCoeff_prime_pow (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    charCoeff χ (p ^ i) = χ p ^ i := by
  rw [← χ.apply_eq_toArithmeticFunction_apply (pow_ne_zero _ hp.ne_zero), Nat.cast_pow, map_pow]

/-- At a single prime, if `η(p) = ψ(p) χ(p)`, the `ψ,η` pair is just
`ζ * χ` twisted by `ψ(p)^k`. This also holds when either value is zero. -/
theorem twisted_zetaMul_prime_pow {p : ℕ} (hp : p.Prime) (hηp : η p = ψ p * χ p) (k : ℕ) :
    (charCoeff ψ * charCoeff η) (p ^ k) = ψ p ^ k * χ.zetaMul (p ^ k) := by
  rw [conv_prime_pow _ _ hp, DirichletCharacter.zetaMul, conv_prime_pow _ _ hp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i + (k - i) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  simp only [charCoeff_prime_pow _ hp, natCoe_apply, zeta_apply, pow_ne_zero _ hp.ne_zero,
    if_false, Nat.cast_one, one_mul, hηp, mul_pow, ← mul_assoc, ← pow_add, hik]

private lemma fourCoeff_prime_pow_of_twist {p : ℕ} (hp : p.Prime) (hχ : χ ^ 2 = 1)
    (hψp : 0 ≤ ψ p) (hηp : η p = ψ p * χ p) (k : ℕ) : 0 ≤ fourCoeff χ ψ η (p ^ k) := by
  rw [fourCoeff, conv_prime_pow _ _ hp]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (DirichletCharacter.zetaMul_nonneg hχ _) ?_
  rw [twisted_zetaMul_prime_pow hp hηp]
  exact mul_nonneg (pow_nonneg hψp _) (DirichletCharacter.zetaMul_nonneg hχ _)

private lemma nonneg_or_eq_neg_one (hχ : χ ^ 2 = 1) (p : ℕ) : 0 ≤ χ p ∨ χ p = -1 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with h | h | h
  · exact .inl (h ▸ le_rfl)
  · exact .inl (h ▸ zero_le_one)
  · exact .inr h

/-- Nonnegative coefficients of the local Euler factor, with no restriction on
`p` relative to the moduli. Choose a nonnegative twisting value among `ψ(p)`,
`χ(p)` and `η(p)`: if the first two are negative, the last equals `1`. -/
theorem fourCoeff_prime_pow_nonneg (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) {p : ℕ} (hp : p.Prime)
    (hηp : η p = χ p * ψ p) (k : ℕ) : 0 ≤ fourCoeff χ ψ η (p ^ k) := by
  rcases nonneg_or_eq_neg_one hψ p with hy | hy
  · exact fourCoeff_prime_pow_of_twist hp hχ hy (hηp.trans (mul_comm ..)) k
  rcases nonneg_or_eq_neg_one hχ p with hx | hx
  · have hswap : fourCoeff χ ψ η = fourCoeff ψ χ η := by
      unfold fourCoeff DirichletCharacter.zetaMul charCoeff; ac_rfl
    rw [hswap]
    exact fourCoeff_prime_pow_of_twist hp hψ hx hηp k
  · have hz : η p = 1 := by simp [hηp, hx, hy]
    have hswap : fourCoeff χ ψ η = fourCoeff χ η ψ := by
      unfold fourCoeff; rw [mul_comm (charCoeff ψ)]
    rw [hswap]
    exact fourCoeff_prime_pow_of_twist hp hχ (hz ▸ zero_le_one) (by rw [hz, one_mul, hy, hx]) k

/-- All Dirichlet coefficients are nonnegative real numbers. -/
theorem fourCoeff_nonneg (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) (hη : ∀ n : ℕ, η n = χ n * ψ n)
    (n : ℕ) : 0 ≤ fourCoeff χ ψ η n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [(isMultiplicative_fourCoeff χ ψ η).multiplicative_factorization _ hn]
    exact Finset.prod_nonneg fun p hp ↦
      fourCoeff_prime_pow_nonneg hχ hψ (Nat.prime_of_mem_primeFactors hp) (hη p) _

/-! ## From the Dirichlet coefficients to Taylor coefficients -/

/-- A nonnegative Dirichlet series dominates its term at `1` on the real axis. -/
theorem one_le_of_hasSum {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n) (ha₁ : a 1 = 1) {x : ℝ} {z : ℂ}
    (h : LSeriesHasSum a x z) : 1 ≤ z := by
  simpa [ha₁] using le_hasSum h 1 (fun n _ ↦ LSeries.term_nonneg (ha n) x)

/-- Transfer mathlib's alternating derivative signs from a nonnegative Dirichlet
series to any function it represents on `1 < re s`. No hypothesis on `F` at its
possible pole is needed. -/
theorem alternating_of_hasSum {a : ℕ → ℂ} {F : ℂ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (hF : ∀ ⦃s : ℂ⦄, 1 < s.re → LSeriesHasSum a s (F s)) {x : ℝ} (hx : 1 < x) (n : ℕ) :
    0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n F x := by
  have hab : LSeries.abscissaOfAbsConv a ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hy ↦ (hF hy).LSeriesSummable
  have heq : {s : ℂ | 1 < s.re}.EqOn F (LSeries a) := fun _ hs ↦ (hF hs).LSeries_eq.symm
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  rw [heq.iteratedDeriv_of_isOpen hopen n (show (x : ℂ) ∈ _ from hx)]
  exact LSeries.iteratedDeriv_alternating ha (hab.trans_lt (EReal.coe_lt_coe_iff.mpr hx)) n

private lemma signed_re_nonneg {n : ℕ} {z : ℂ} (h : 0 ≤ (-1 : ℂ) ^ n * z) :
    0 ≤ (-1 : ℝ) ^ n * z.re := by
  rw [← Complex.re_ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  exact Complex.re_le_re h

private lemma signed_div_factorial_nonneg {n : ℕ} {z : ℂ} (h : 0 ≤ (-1 : ℝ) ^ n * z.re) :
    0 ≤ (-1 : ℝ) ^ n * (z / n.factorial).re := by
  rw [Complex.div_natCast_re, ← mul_div_assoc]
  exact div_nonneg h (Nat.cast_nonneg _)

variable [NeZero q]

/-- The two-factor analytic product, with the Riemann zeta function (not the
principal L-function at the character's level). -/
noncomputable def twoProduct (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  riemannZeta s * χ.LFunction s

private lemma charCoeff_hasSum (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (charCoeff χ) s (χ.LFunction s) := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeriesHasSum_congr _ _ χ.apply_eq_toArithmeticFunction_apply).mp
    (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum

/-- `χ.zetaMul` is the sequence of Dirichlet coefficients of the two-factor product. -/
theorem twoProduct_hasSum (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum χ.zetaMul s (twoProduct χ s) :=
  ArithmeticFunction.LSeriesHasSum_mul (f := (zeta : ArithmeticFunction ℂ))
    (ArithmeticFunction.LSeriesHasSum_zeta hs) (charCoeff_hasSum χ hs)

theorem twoProduct_center (hχ : χ ^ 2 = 1) : 1 ≤ (twoProduct χ 2).re :=
  Complex.re_le_re (one_le_of_hasSum (DirichletCharacter.zetaMul_nonneg hχ)
    χ.isMultiplicative_zetaMul.map_one (x := 2) (twoProduct_hasSum χ (by norm_num)))

theorem twoProduct_iteratedDeriv_nonneg (hχ : χ ^ 2 = 1) (n : ℕ) :
    0 ≤ (-1 : ℝ) ^ n * (iteratedDeriv n (twoProduct χ) 2).re :=
  signed_re_nonneg (alternating_of_hasSum (DirichletCharacter.zetaMul_nonneg hχ)
    (fun _ hs ↦ twoProduct_hasSum χ hs) (x := 2) (by norm_num) n)

/-- Normalized sign, definitionally the `coeff_nonneg` input for `SiegelTaylor.Hypotheses`. -/
theorem twoProduct_coeff_nonneg (hχ : χ ^ 2 = 1) (n : ℕ) :
    0 ≤ (-1 : ℝ) ^ n * (iteratedDeriv n (twoProduct χ) 2 / n.factorial).re :=
  signed_div_factorial_nonneg (twoProduct_iteratedDeriv_nonneg hχ n)

variable [NeZero r] [NeZero t]

/-- The analytic four-factor product, keeping the first two L-functions at their
original levels. The product character `η` can be on any suitable level. -/
noncomputable def fourProduct (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (η : DirichletCharacter ℂ t) (s : ℂ) : ℂ :=
  riemannZeta s * χ.LFunction s * ψ.LFunction s * η.LFunction s

/-- Absolute convergence to the actual analytic product throughout `1 < re s`. -/
theorem fourProduct_hasSum (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (η : DirichletCharacter ℂ t) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fourCoeff χ ψ η) s (fourProduct χ ψ η s) := by
  simpa only [fourCoeff, fourProduct, twoProduct, mul_assoc] using
    ArithmeticFunction.LSeriesHasSum_mul (twoProduct_hasSum χ hs)
      (ArithmeticFunction.LSeriesHasSum_mul (charCoeff_hasSum ψ hs) (charCoeff_hasSum η hs))

/-- The Euler product over *all* primes. In particular only the last factor uses
both characters; neither of the individual character factors is lifted to a new level. -/
theorem fourProduct_hasProd (hη : ∀ n : ℕ, η n = χ n * ψ n) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦
      let T := (p : ℂ) ^ (-s)
      (1 - T)⁻¹ * (1 - χ p * T)⁻¹ * (1 - ψ p * T)⁻¹ * (1 - χ p * ψ p * T)⁻¹)
      (fourProduct χ ψ η s) := by
  simpa only [fourProduct, χ.LFunction_eq_LSeries hs, ψ.LFunction_eq_LSeries hs,
    η.LFunction_eq_LSeries hs, hη] using (((riemannZeta_eulerProduct_hasProd hs).mul
    (χ.LSeries_eulerProduct_hasProd hs)).mul (ψ.LSeries_eulerProduct_hasProd hs)).mul
    (η.LSeries_eulerProduct_hasProd hs)

theorem fourProduct_center (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) (hη : ∀ n : ℕ, η n = χ n * ψ n) :
    1 ≤ (fourProduct χ ψ η 2).re :=
  Complex.re_le_re (one_le_of_hasSum (fourCoeff_nonneg hχ hψ hη) (fourCoeff_one χ ψ η)
    (x := 2) (fourProduct_hasSum χ ψ η (by norm_num)))

theorem fourProduct_iteratedDeriv_nonneg (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1)
    (hη : ∀ k : ℕ, η k = χ k * ψ k) (n : ℕ) :
    0 ≤ (-1 : ℝ) ^ n * (iteratedDeriv n (fourProduct χ ψ η) 2).re :=
  signed_re_nonneg (alternating_of_hasSum (fourCoeff_nonneg hχ hψ hη)
    (fun _ hs ↦ fourProduct_hasSum χ ψ η hs) (x := 2) (by norm_num) n)

/-- Normalized sign for use directly as `SiegelTaylor.Hypotheses.coeff_nonneg`. -/
theorem fourProduct_coeff_nonneg (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1)
    (hη : ∀ k : ℕ, η k = χ k * ψ k) (n : ℕ) :
    0 ≤ (-1 : ℝ) ^ n * (iteratedDeriv n (fourProduct χ ψ η) 2 / n.factorial).re :=
  signed_div_factorial_nonneg (fourProduct_iteratedDeriv_nonneg hχ hψ hη n)

/-- The Taylor positivity inputs for two characters of arbitrary positive levels,
with no auxiliary character or compatibility hypothesis to supply. -/
theorem productChar_positivity (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) :
    let F := fourProduct χ ψ (productChar χ ψ)
    1 ≤ (F 2).re ∧ ∀ n : ℕ, 0 ≤ (-1 : ℝ) ^ n * (iteratedDeriv n F 2 / n.factorial).re :=
  ⟨fourProduct_center hχ hψ (productChar_natCast χ ψ),
   fourProduct_coeff_nonneg hχ hψ (productChar_natCast χ ψ)⟩

end SiegelPositive
