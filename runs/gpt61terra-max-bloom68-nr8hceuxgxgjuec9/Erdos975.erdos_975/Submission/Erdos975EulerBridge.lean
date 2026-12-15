import Submission.Erdos975SourceAudit
import Submission.TauCetiPort.NumberTheory.ArithmeticDirichletSeries.EulerProduct
import Submission.TauCetiPort.NumberTheory.ArithmeticDirichletSeries.Moebius
import Submission.TauCetiPort.NumberTheory.ArithmeticDirichletSeries.Trivial

/-!
# Ported ideal Euler products and the root-count correction

The imported TauCeti source was ported from its newer toolchain to this
project under `Submission.TauCetiPort`.  This file checks that its formal
Euler-product and ideal Möbius-inversion results apply to the real-valued
ideal norm coefficients in `Erdos975SourceAudit`.  It proves multiplicativity
of those coefficients, of their Dirichlet inverse, and of the canonical
polynomial root-count correction.  This does *not* prove that the correction
is absolutely summable at 1, that its mass is positive, or the Erdős 975
divisor-sum limit.
-/

open Filter Finset Topology Polynomial
open scoped nonZeroDivisors NumberField
namespace Erdos975SourceAudit

/-- TauCeti’s regrouping of the trivial ideal weight is the complex cast of
the real norm coefficient. -/
theorem normCoeff_one_eq_idealCoeff (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) n = (idealCoeff K n : ℂ) := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [TauCeti.normCoeff_one_apply, TauCeti.dedekindZetaCoeff, idealCoeff, hn]

/-- The ported formal Euler-product theorem gives multiplicativity of the
ideal norm coefficient. -/
theorem idealCoeff_multiplicative (K : Type*) [Field K] [NumberField K] :
    (idealCoeff K).IsMultiplicative := by
  have hm : (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)).IsMultiplicative := by
    rw [TauCeti.IdealArithmeticFunction.normCoeff_eq_eulerProduct
      TauCeti.IdealArithmeticFunction.isMultiplicative_one]
    exact TauCeti.IdealArithmeticFunction.isMultiplicative_eulerProduct rfl
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨idealCoeff_one K, ?_⟩
  intro m n hm0 hn0 hcop
  have h := hm.map_mul_of_coprime hcop
  simp only [normCoeff_one_eq_idealCoeff] at h
  exact_mod_cast h

noncomputable def complexCoe : ArithmeticFunction ℝ →+* ArithmeticFunction ℂ where
  toFun f := ⟨fun n ↦ (f n : ℂ), by simp⟩
  map_one' := by ext n; by_cases hn : n = 1 <;> simp [hn]
  map_mul' f g := by
    ext n
    change (((f * g) n : ℝ) : ℂ) =
      ∑ x ∈ n.divisorsAntidiagonal, (f x.1 : ℂ) * (g x.2 : ℂ)
    simp [ArithmeticFunction.mul_apply, Complex.ofReal_sum]
  map_zero' := by ext n; simp
  map_add' f g := by
    ext n
    change (((f + g) n : ℝ) : ℂ) = (f n : ℂ) + (g n : ℂ)
    simp

theorem complexCoe_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    complexCoe f n = (f n : ℂ) := rfl

theorem normCoeff_one_eq_complexCoe (K : Type*) [Field K] [NumberField K] :
    TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) = complexCoe (idealCoeff K) := by
  ext n
  exact normCoeff_one_eq_idealCoeff K n

/-- The real Dirichlet inverse is the norm-regrouped ideal Möbius function. -/
theorem inverse_eq_normCoeff_moebius (K : Type*) [Field K] [NumberField K] :
    complexCoe (idealInverse K) = TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.moebius := by
  have h₁ : complexCoe (idealInverse K) * TauCeti.normCoeff K 1 = 1 := by
    rw [normCoeff_one_eq_complexCoe, ← map_mul, inverse_mul_idealCoeff, map_one]
  have h₂ : TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.moebius * TauCeti.normCoeff K 1 = 1 :=
    TauCeti.IdealArithmeticFunction.normCoeff_moebius_mul_normCoeff_one
  calc
    complexCoe (idealInverse K) = complexCoe (idealInverse K) * 1 := (mul_one _).symm
    _ = complexCoe (idealInverse K) *
        (TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.moebius * TauCeti.normCoeff K 1) := by rw [h₂]
    _ = (complexCoe (idealInverse K) * TauCeti.normCoeff K 1) *
        TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.moebius := by ring
    _ = TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.moebius := by rw [h₁, one_mul]

theorem idealInverse_multiplicative (K : Type*) [Field K] [NumberField K] :
    (idealInverse K).IsMultiplicative := by
  have hm : (TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.moebius).IsMultiplicative := by
    rw [TauCeti.IdealArithmeticFunction.normCoeff_eq_eulerProduct
      TauCeti.IdealArithmeticFunction.isMultiplicative_moebius]
    exact TauCeti.IdealArithmeticFunction.isMultiplicative_eulerProduct
      TauCeti.IdealArithmeticFunction.moebius_one
  rw [← inverse_eq_normCoeff_moebius] at hm
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨?_, ?_⟩
  · have h := hm.map_one
    change ((idealInverse K 1 : ℝ) : ℂ) = 1 at h
    exact_mod_cast h
  · intro m n hm0 hn0 hcop
    have h := hm.map_mul_of_coprime hcop
    change ((idealInverse K (m*n) : ℝ) : ℂ) =
      (idealInverse K m : ℂ) * (idealInverse K n : ℂ) at h
    exact_mod_cast h

/-- For every integral polynomial, the canonical ideal correction is
multiplicative.  Its good-prime coefficients vanish by
`polynomialRootCorrection_good_prime` when the polynomial is a minimal
polynomial. -/
theorem polynomialRootCorrection_multiplicative (K : Type*) [Field K] [NumberField K]
    (f : ℤ[X]) : (idealCorrection K (polynomialRootCoeff f)).IsMultiplicative :=
  (polynomialRootCoeff_multiplicative f).mul (idealInverse_multiplicative K)

/-- For an absolutely summable multiplicative function, strictly positive
local Euler factors make the whole Euler product strictly positive.  The
proof uses unique factorization of positive prime powers to show that the
local tails are summable, not merely the convergence of finite products. -/
theorem positive_tsum_of_positive_local_factors (F : ArithmeticFunction ℝ)
    (hm : F.IsMultiplicative) (habs : Summable (fun n ↦ ‖F n‖))
    (hlocal : ∀ p : Nat.Primes, 0 < ∑' k : ℕ, F ((p : ℕ) ^ k)) :
    0 < ∑' n, F n := by
  let u : Nat.Primes → ℝ := fun p ↦ ∑' k : ℕ, F ((p : ℕ) ^ (k + 1))
  have hinj : Function.Injective (fun pk : Nat.Primes × ℕ ↦ (pk.1 : ℕ) ^ (pk.2 + 1)) := by
    intro ⟨p, k⟩ ⟨q, l⟩ hpq
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj p.property q.property hpq
    have h1' : p = q := Subtype.ext h1
    subst q
    change k = l at h2
    subst l
    rfl
  have hpair : Summable (fun pk : Nat.Primes × ℕ ↦ ‖F ((pk.1 : ℕ) ^ (pk.2 + 1))‖) :=
    habs.comp_injective hinj
  have hbound : Summable (fun p : Nat.Primes ↦ ∑' k : ℕ, ‖F ((p : ℕ) ^ (k + 1))‖) :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hpair |>.2
  have hu : Summable (fun p ↦ ‖u p‖) := by
    apply hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro p
    exact norm_tsum_le_tsum_norm (hpair.prod_factor p)
  have hloc (p : Nat.Primes) : 1 + u p = ∑' k : ℕ, F ((p : ℕ) ^ k) := by
    have hsingle : Summable (fun k : ℕ ↦ F ((p : ℕ) ^ k)) :=
      (habs.comp_injective (Nat.pow_right_injective p.property.one_lt)).of_norm
    rw [hsingle.tsum_eq_zero_add]
    simp [u, hm.map_one]
  have heul := hm.eulerProduct_tprod habs
  have hprodne : (∏' p : Nat.Primes, (1 + u p)) ≠ 0 := by
    apply tprod_one_add_ne_zero_of_summable
    · intro p
      rw [hloc]
      exact (hlocal p).ne'
    · exact hu
  have hprodnonneg : 0 ≤ ∏' p : Nat.Primes, (1 + u p) :=
    tprod_nonneg (fun p ↦ by rw [hloc]; exact (hlocal p).le)
  have hprodeq : (∏' p : Nat.Primes, (1 + u p)) = ∑' n, F n := by
    calc
      (∏' p : Nat.Primes, (1 + u p)) = ∏' p : Nat.Primes, ∑' k : ℕ, F ((p : ℕ) ^ k) :=
        tprod_congr hloc
      _ = ∑' n, F n := heul
  rw [← hprodeq]
  exact lt_of_le_of_ne hprodnonneg (Ne.symm hprodne)

/-- Coefficientwise division by the index, preserving the zero coefficient. -/
noncomputable def divideByIndex (F : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  F.pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ)

theorem divideByIndex_apply (F : ArithmeticFunction ℝ) (n : ℕ) :
    divideByIndex F n = F n / (n : ℝ) := by
  simp [divideByIndex, ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.id_apply]

theorem divideByIndex_multiplicative (F : ArithmeticFunction ℝ) (hm : F.IsMultiplicative) :
    (divideByIndex F).IsMultiplicative :=
  hm.pdiv ArithmeticFunction.isMultiplicative_id.natCast

/-- The only remaining assumptions for a positive root mean along this
route are absolute summability of the correction and positivity of each
local correction factor.  Neither is established here for arbitrary `f`. -/
theorem positive_root_mean_of_local_corrections (K : Type*) [Field K] [NumberField K]
    (f : ℤ[X])
    (habs : Summable (fun n ↦ ‖idealCorrection K (polynomialRootCoeff f) n / (n : ℝ)‖))
    (hlocal : ∀ p : Nat.Primes, 0 < ∑' k : ℕ,
      idealCorrection K (polynomialRootCoeff f) ((p : ℕ) ^ k) / (((p : ℕ) ^ k : ℕ) : ℝ)) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Ioc 0 N, polynomialRootCoeff f n) / (N : ℝ)) atTop (𝓝 c) := by
  apply positive_mean_of_summable_idealCorrection K _ habs
  have hp := positive_tsum_of_positive_local_factors
    (divideByIndex (idealCorrection K (polynomialRootCoeff f)))
    (divideByIndex_multiplicative _ (polynomialRootCorrection_multiplicative K f))
    (by simpa only [divideByIndex_apply] using habs)
    (by simpa only [divideByIndex_apply] using hlocal)
  simpa only [divideByIndex_apply] using hp

/-- For the test polynomial `X`, there is exactly one residue root at each
positive modulus. -/
theorem root_X_apply (n : ℕ) : polynomialRootCoeff (X : ℤ[X]) n = if n = 0 then 0 else 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · have : Unique {r : ZMod n // ((X : ℤ[X]).map (Int.castRingHom (ZMod n))).IsRoot r} := {
      default := ⟨0, by simp [Polynomial.IsRoot]⟩
      uniq := fun r ↦ Subtype.ext (by simpa [Polynomial.IsRoot] using r.2) }
    have hc : Nat.card {r : ZMod n //
        ((X : ℤ[X]).map (Int.castRingHom (ZMod n))).IsRoot r} = 1 := Nat.card_unique
    simp only [polynomialRootCoeff, ArithmeticFunction.coe_mk, if_neg hn, hc, Nat.cast_one]

/-- The ported TauCeti calculation for `ℚ` agrees with the real norm
coefficient used here. -/
theorem idealCoeff_rat_apply (n : ℕ) : idealCoeff ℚ n = if n = 0 then 0 else 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [idealCoeff, ArithmeticFunction.coe_mk, if_neg hn]
    change (TauCeti.dedekindZetaCoeff ℚ n : ℝ) = 1
    rw [TauCeti.dedekindZetaCoeff_rat]
    norm_num

theorem rootCoeff_X_eq_idealCoeff_rat : polynomialRootCoeff (X : ℤ[X]) = idealCoeff ℚ := by
  ext n
  rw [root_X_apply, idealCoeff_rat_apply]

theorem rootCorrection_X_eq_one : idealCorrection ℚ (polynomialRootCoeff (X : ℤ[X])) = 1 := by
  rw [rootCoeff_X_eq_idealCoeff_rat, idealCorrection, mul_comm, inverse_mul_idealCoeff]

theorem rootCorrection_X_abssum :
    Summable (fun n ↦ ‖idealCorrection ℚ (polynomialRootCoeff (X : ℤ[X])) n / (n : ℝ)‖) := by
  apply summable_of_ne_finset_zero (s := {1})
  intro n hn
  have hn1 : n ≠ 1 := by simpa using hn
  simp [rootCorrection_X_eq_one, ArithmeticFunction.one_apply_ne hn1]

theorem rootCorrection_X_sum :
    (∑' n, idealCorrection ℚ (polynomialRootCoeff (X : ℤ[X])) n / (n : ℝ)) = 1 := by
  rw [tsum_eq_single 1]
  · simp [rootCorrection_X_eq_one]
  · intro n hn
    simp [rootCorrection_X_eq_one, ArithmeticFunction.one_apply_ne hn]

/-- A nonvacuous test of the conditional transfer: for `X`, all the correction
hypotheses are discharged and the root-count mean has a positive limit. -/
theorem root_X_mean_positive :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Ioc 0 N, polynomialRootCoeff (X : ℤ[X]) n) / (N : ℝ))
      atTop (𝓝 c) := by
  apply positive_mean_of_summable_idealCorrection ℚ _ rootCorrection_X_abssum
  rw [rootCorrection_X_sum]
  norm_num

/-- The local-factor version is also inhabited in the `X` test case. -/
theorem root_X_positive_local (p : Nat.Primes) :
    0 < ∑' k : ℕ, idealCorrection ℚ (polynomialRootCoeff (X : ℤ[X])) ((p : ℕ) ^ k) /
      (((p : ℕ) ^ k : ℕ) : ℝ) := by
  have hsum : (∑' k : ℕ, idealCorrection ℚ (polynomialRootCoeff (X : ℤ[X])) ((p : ℕ) ^ k) /
      (((p : ℕ) ^ k : ℕ) : ℝ)) = 1 := by
    rw [tsum_eq_single 0]
    · simp [rootCorrection_X_eq_one]
    · intro k hk
      have hne : (p : ℕ) ^ k ≠ 1 := (Nat.one_lt_pow hk p.property.one_lt).ne'
      simp [rootCorrection_X_eq_one, ArithmeticFunction.one_apply_ne hne]
  rw [hsum]
  norm_num

theorem root_X_mean_positive_local :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Ioc 0 N, polynomialRootCoeff (X : ℤ[X]) n) / (N : ℝ))
      atTop (𝓝 c) :=
  positive_root_mean_of_local_corrections ℚ _ rootCorrection_X_abssum root_X_positive_local

#print axioms positive_root_mean_of_local_corrections
#print axioms root_X_mean_positive_local
#print axioms root_X_mean_positive
#print axioms TauCeti.IdealArithmeticFunction.normCoeff_eq_eulerProduct
#print axioms TauCeti.IdealArithmeticFunction.normCoeff_moebius_mul_normCoeff_one
#print axioms polynomialRootCorrection_multiplicative
end Erdos975SourceAudit
