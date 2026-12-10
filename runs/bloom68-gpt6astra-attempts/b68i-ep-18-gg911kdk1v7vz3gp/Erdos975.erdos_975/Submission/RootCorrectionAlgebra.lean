import Submission.RootArithmetic
import Submission.IdealLocalFactors
import Mathlib.NumberTheory.ArithmeticFunction.LFunction

/-!
# The formal root-counting correction

The local correction is the product of the polynomial-root series and the
finite ideal Euler denominator. Its formal Euler product is multiplicative
and reconstructs the root-counting arithmetic function by Dirichlet convolution.
No good-prime comparison or root bounds are needed for this algebraic identity.
-/

open Filter

namespace Erdos975

noncomputable section

namespace RootCorrection

/-- Restriction of a Dirichlet series to powers of a prime, as an ordinary
power series. Dirichlet convolution becomes power-series multiplication. -/
def primeSeriesHom (p : ℕ) (hp : p.Prime) :
    ArithmeticFunction ℝ →* PowerSeries ℝ where
  toFun a := PowerSeries.mk fun k ↦ a (p ^ k)
  map_one' := by
    ext k
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, ArithmeticFunction.one_apply]
    simp [hp.ne_one]
  map_mul' a b := by
    ext k
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j ↦ a i * b j),
      Nat.sum_divisors_prime_pow hp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.pow_div (Finset.mem_range_succ_iff.mp hi) hp.pos]

@[simp] theorem coeff_primeSeriesHom (p : ℕ) (hp : p.Prime)
    (a : ArithmeticFunction ℝ) (k : ℕ) :
    PowerSeries.coeff k (primeSeriesHom p hp a) = a (p ^ k) := by
  simp [primeSeriesHom]

@[simp] theorem primeSeriesHom_ofPowerSeries (p : ℕ) (hp : p.Prime)
    (F : PowerSeries ℝ) :
    primeSeriesHom p hp (ArithmeticFunction.ofPowerSeries p F) = F := by
  ext k
  simp [ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]

/-- A local factor at a different prime restricts to the unit series. -/
theorem primeSeriesHom_ofPowerSeries_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) (F : PowerSeries ℝ) (hF : PowerSeries.constantCoeff F = 1) :
    primeSeriesHom p hp (ArithmeticFunction.ofPowerSeries q F) = 1 := by
  ext k
  rw [coeff_primeSeriesHom]
  by_cases hk : k = 0
  · simp [hk, hF]
  rw [PowerSeries.coeff_one, if_neg hk,
    ArithmeticFunction.ofPowerSeries_apply hq.one_lt, Function.extend_apply', Pi.zero_apply]
  rintro ⟨j, hj⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact (Nat.one_lt_pow hk hp.one_lt).ne (by simpa only [pow_zero] using hj)
  have hqp' : q ∣ p := hq.dvd_of_dvd_pow (hj ▸ dvd_pow_self q hj0)
  exact hqp ((Nat.dvd_prime hp).mp hqp' |>.resolve_left hq.ne_one)

/-- The formal Euler product of normalized prime-local series has exactly the
prescribed coefficients at powers of each prime. -/
theorem eulerProduct_ofPowerSeries_apply_pow
    (F : Nat.Primes → PowerSeries ℝ)
    (hF : ∀ p, PowerSeries.constantCoeff (F p) = 1)
    (p : Nat.Primes) (k : ℕ) :
    ArithmeticFunction.eulerProduct
      (fun q : Nat.Primes ↦ ArithmeticFunction.ofPowerSeries q (F q)) (p ^ k) =
      PowerSeries.coeff k (F p) := by
  classical
  let : Northcott (fun q : Nat.Primes ↦ (q : ℕ)) :=
    ⟨fun n ↦ (Set.finite_Iic n).preimage Subtype.val_injective.injOn⟩
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
    (fun q : Nat.Primes ↦ (q : ℕ)) F hF (p ^ k)
  have hmem : ∀ᶠ s : Finset Nat.Primes in atTop, p ∈ s :=
    eventually_atTop.mpr ⟨{p}, fun s hs ↦ hs (Finset.mem_singleton_self p)⟩
  obtain ⟨s, hs, hps⟩ := (hev.and hmem).exists
  rw [← hs, ← coeff_primeSeriesHom (p : ℕ) p.property, map_prod]
  congr 1
  rw [Finset.prod_eq_single p]
  · exact primeSeriesHom_ofPowerSeries _ p.property _
  · intro q _ hqp
    exact primeSeriesHom_ofPowerSeries_ne p.property q.property
      (fun h ↦ hqp (Subtype.ext h)) _ (hF q)
  · exact fun hp ↦ (hp hps).elim

end RootCorrection

variable (K : Type*) [Field K] [NumberField K] (f : Polynomial ℤ)

/-- The generating series `R_p` of polynomial-root counts. -/
def polynomialRootLocalSeries (p : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ polynomialRootArithmetic f (p ^ k)

@[simp] theorem coeff_polynomialRootLocalSeries (p k : ℕ) :
    PowerSeries.coeff k (polynomialRootLocalSeries f p) =
      polynomialRootArithmetic f (p ^ k) := by
  simp [polynomialRootLocalSeries]

@[simp] theorem constantCoeff_polynomialRootLocalSeries (p : ℕ) :
    PowerSeries.constantCoeff (polynomialRootLocalSeries f p) = 1 := by
  simp [polynomialRootLocalSeries, PowerSeries.constantCoeff_mk]

/-- The local correction `B_p = R_p P_p`. -/
def rootCorrectionLocalSeries (p : ℕ) : PowerSeries ℝ :=
  polynomialRootLocalSeries f p * (idealLocalPolynomial K p).toPowerSeries

@[simp] theorem constantCoeff_rootCorrectionLocalSeries (p : ℕ) :
    PowerSeries.constantCoeff (rootCorrectionLocalSeries K f p) = 1 := by
  simp [rootCorrectionLocalSeries]

/-- The canonical multiplicative correction, constructed from its local series
using the formal `ofPowerSeries` / `eulerProduct` APIs. -/
def rootCorrection : ArithmeticFunction ℝ :=
  ArithmeticFunction.eulerProduct (fun p : Nat.Primes ↦
    ArithmeticFunction.ofPowerSeries p (rootCorrectionLocalSeries K f p))

theorem rootCorrection_isMultiplicative : (rootCorrection K f).IsMultiplicative := by
  apply ArithmeticFunction.isMultiplicative_eulerProduct
  intro p
  exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow p
    p.property.isPrimePow _ (constantCoeff_rootCorrectionLocalSeries K f p)

@[simp] theorem rootCorrection_one : rootCorrection K f 1 = 1 :=
  (rootCorrection_isMultiplicative K f).1

/-- The correction's prime-power coefficients are the coefficients of `R_p P_p`. -/
theorem rootCorrection_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    rootCorrection K f (p ^ k) =
      PowerSeries.coeff k (rootCorrectionLocalSeries K f p) :=
  RootCorrection.eulerProduct_ofPowerSeries_apply_pow _
    (fun p ↦ constantCoeff_rootCorrectionLocalSeries K f p) ⟨p, hp⟩ k

/-- The discrepancy of prime coefficients is exactly the correction at that prime. -/
theorem rootCorrection_prime {p : ℕ} (hp : p.Prime) :
    rootCorrection K f p = polynomialRootArithmetic f p - idealNormArithmetic K p := by
  simpa only [pow_one, rootCorrectionLocalSeries, coeff_one_mul_idealLocalPolynomial K hp,
    coeff_polynomialRootLocalSeries, constantCoeff_polynomialRootLocalSeries, mul_one] using
    rootCorrection_prime_pow K f hp 1

/-- Good-prime agreement kills the linear local correction term. -/
theorem rootCorrection_prime_eq_zero {p : ℕ} (hp : p.Prime)
    (hgood : polynomialRootArithmetic f p = idealNormArithmetic K p) :
    rootCorrection K f p = 0 := by
  rw [rootCorrection_prime K f hp, hgood, sub_self]

/-- The formal comparison identity holds for every integer polynomial and every
number field, without irreducibility, root bounds, or good-prime hypotheses. -/
theorem polynomialRootArithmetic_eq_idealNormArithmetic_mul_rootCorrection :
    polynomialRootArithmetic f = idealNormArithmetic K * rootCorrection K f := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (polynomialRootArithmetic_isMultiplicative f) _
    ((idealNormArithmetic_isMultiplicative K).mul (rootCorrection_isMultiplicative K f))).mpr
  intro p k hp
  have hb : RootCorrection.primeSeriesHom p hp (rootCorrection K f) =
      rootCorrectionLocalSeries K f p := by
    ext i
    simpa only [RootCorrection.coeff_primeSeriesHom] using rootCorrection_prime_pow K f hp i
  have ha : RootCorrection.primeSeriesHom p hp (idealNormArithmetic K) =
      idealLocalSeries K p := rfl
  have h := congrArg (PowerSeries.coeff k)
    (idealLocalSeries_mul_correction K hp (polynomialRootLocalSeries f p))
  rw [← RootCorrection.coeff_primeSeriesHom p hp
    (idealNormArithmetic K * rootCorrection K f), map_mul, ha, hb]
  simpa only [coeff_polynomialRootLocalSeries, rootCorrectionLocalSeries] using h.symm

end

end Erdos975
