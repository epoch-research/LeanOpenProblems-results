import Submission.EulerCorrection
import Submission.PolynomialRootField
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp

/-!
# Ideal-counting coefficients and Euler corrections

Algebraic ingredients for the positive ordinary root mean. All arithmetic
functions here use Dirichlet convolution and vanish at index zero.
-/

noncomputable section

open Finset ArithmeticFunction Ideal NumberField
open scoped nonZeroDivisors

namespace Erdos975.PolynomialRootMean

variable (K : Type*) [Field K] [NumberField K]

@[simp] theorem idealCoefficients_one : idealCoefficients K 1 = 1 := by
  simp [idealCoefficients, Ideal.absNorm_eq_one_iff]

theorem idealCoefficients_nonneg (n : ℕ) : 0 ≤ idealCoefficients K n := by
  change 0 ≤ if n = 0 then 0 else (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ)
  split_ifs <;> positivity

/-- Ideals with coprime norms are relatively prime as elements of the ideal monoid. -/
theorem ideal_isRelPrime_of_coprime_norm {I J : Ideal (𝓞 K)}
    (h : (absNorm I).Coprime (absNorm J)) : IsRelPrime I J := by
  intro D hDI hDJ
  apply Ideal.isUnit_iff.mpr
  apply Ideal.absNorm_eq_one_iff.mp
  apply Nat.dvd_one.mp
  simpa only [h.gcd_eq_one] using
    Nat.dvd_gcd (map_dvd absNorm hDI) (map_dvd absNorm hDJ)

/-- A factorization of the norm into coprime positive integers uniquely splits
the ideal. This is the surjectivity part of ideal-counting multiplicativity. -/
theorem exists_ideal_mul_of_norm_coprime (I : Ideal (𝓞 K)) :
    ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → m.Coprime n → absNorm I = m * n →
      ∃ A B : Ideal (𝓞 K), absNorm A = m ∧ absNorm B = n ∧ A * B = I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
      intro m n hm hn hmn hnorm
      have : m * n = 0 := by simpa using hnorm.symm
      exact (mul_ne_zero hm hn this).elim
  | h₂ I hI =>
      intro m n hm hn hmn hnorm
      have hItop := Ideal.isUnit_iff.mp hI
      subst I
      have hmn1 : m * n = 1 := by simpa using hnorm.symm
      have hm1 : m = 1 := Nat.eq_one_of_dvd_one ⟨n, hmn1.symm⟩
      subst m
      simp only [one_mul] at hmn1
      subst n
      exact ⟨1, 1, by simp, by simp, by simp⟩
  | h₃ I P hI hP ih =>
      intro m n hm hn hmn hnorm
      have hPmax : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
      let : P.IsMaximal := hPmax
      obtain ⟨q, e, he, hqmem, hq, hNP⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
      have hNP0 : absNorm P ≠ 0 := by rw [hNP]; exact pow_ne_zero _ hq.ne_zero
      have hdvd : absNorm P ∣ m * n := by
        rw [← hnorm, map_mul]
        exact dvd_mul_right _ _
      have hsplit : absNorm P ∣ m ∨ absNorm P ∣ n := by
        by_cases hqm : q ∣ m
        · left
          have hqn : q.Coprime n := hmn.of_dvd_left hqm
          exact (hNP ▸ hqn.pow_left e).dvd_of_dvd_mul_right hdvd
        · right
          have hqm' : q.Coprime m := hq.coprime_iff_not_dvd.mpr hqm
          exact (hNP ▸ hqm'.pow_left e).dvd_of_dvd_mul_left hdvd
      have aux (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b)
          (hnorm' : absNorm (P * I) = a * b) (hdiv : absNorm P ∣ a) :
          ∃ A B : Ideal (𝓞 K), absNorm A = a ∧ absNorm B = b ∧ A * B = P * I := by
        have hdiv0 : a / absNorm P ≠ 0 := by
          intro hz
          have := Nat.mul_div_cancel' hdiv
          rw [hz, mul_zero] at this
          exact ha this.symm
        have hInorm : absNorm I = (a / absNorm P) * b := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hNP0)
          rw [← map_mul, hnorm', ← mul_assoc, Nat.mul_div_cancel' hdiv]
        obtain ⟨A, B, hA, hB, hAB⟩ := ih (a / absNorm P) b hdiv0 hb
          (hab.of_dvd_left (Nat.div_dvd_of_dvd hdiv)) hInorm
        refine ⟨P * A, B, ?_, hB, ?_⟩
        · rw [map_mul, hA, Nat.mul_div_cancel' hdiv]
        · rw [mul_assoc, hAB]
      rcases hsplit with hPm | hPn
      · exact aux m n hm hn hmn hnorm hPm
      · obtain ⟨B, A, hB, hA, hBA⟩ := aux n m hn hm hmn.symm
          (by simpa only [mul_comm m n] using hnorm) hPn
        exact ⟨A, B, hA, hB, by simpa only [mul_comm A B] using hBA⟩

/-- Multiplication is injective on a pair of coprime norm fibers. -/
theorem ideal_mul_injective_of_coprime_norm {m n : ℕ} (hmn : m.Coprime n) :
    Function.Injective (fun x : {I : Ideal (𝓞 K) // absNorm I = m} ×
      {I : Ideal (𝓞 K) // absNorm I = n} => x.1.1 * x.2.1) := by
  rintro ⟨A, B⟩ ⟨C, D⟩ heq
  change A.1 * B.1 = C.1 * D.1 at heq
  have hAD : IsRelPrime A.1 D.1 :=
    ideal_isRelPrime_of_coprime_norm K (by simpa only [A.2, D.2] using hmn)
  have hCB : IsRelPrime C.1 B.1 :=
    ideal_isRelPrime_of_coprime_norm K (by simpa only [C.2, B.2] using hmn)
  have hAC : A.1 ∣ C.1 := hAD.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right A.1 B.1)
  have hCA : C.1 ∣ A.1 := hCB.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right C.1 D.1)
  have hA : A = C := Subtype.ext (le_antisymm
    (Ideal.dvd_iff_le.mp hCA) (Ideal.dvd_iff_le.mp hAC))
  have hBC : IsRelPrime B.1 C.1 := hCB.symm
  have hDA : IsRelPrime D.1 A.1 := hAD.symm
  have hBD : B.1 ∣ D.1 := hBC.dvd_of_dvd_mul_left (heq ▸ dvd_mul_left B.1 A.1)
  have hDB : D.1 ∣ B.1 := hDA.dvd_of_dvd_mul_left (heq.symm ▸ dvd_mul_left D.1 C.1)
  have hB : B = D := Subtype.ext (le_antisymm
    (Ideal.dvd_iff_le.mp hDB) (Ideal.dvd_iff_le.mp hBD))
  exact Prod.ext hA hB

/-- The ideal-counting coefficients form a multiplicative arithmetic function. -/
theorem idealCoefficients_isMultiplicative : (idealCoefficients K).IsMultiplicative := by
  classical
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨idealCoefficients_one K, fun {m n} hm hn hmn => ?_⟩
  rw [idealCoefficients_apply_pos K (Nat.pos_of_ne_zero (mul_ne_zero hm hn)),
    idealCoefficients_apply_pos K (Nat.pos_of_ne_zero hm),
    idealCoefficients_apply_pos K (Nat.pos_of_ne_zero hn), ← Nat.cast_mul]
  congr 1
  rw [← Nat.card_prod]
  apply (Nat.card_congr (Equiv.ofBijective
    (fun x : {I : Ideal (𝓞 K) // absNorm I = m} ×
        {I : Ideal (𝓞 K) // absNorm I = n} =>
      (⟨x.1.1 * x.2.1, by rw [map_mul, x.1.2, x.2.2]⟩ :
        {I : Ideal (𝓞 K) // absNorm I = m * n})) ?_)).symm
  constructor
  · intro x y h
    exact ideal_mul_injective_of_coprime_norm K hmn (congrArg Subtype.val h)
  · intro I
    obtain ⟨A, B, hA, hB, hAB⟩ := exists_ideal_mul_of_norm_coprime K I.1 m n hm hn hmn I.2
    exact ⟨(⟨A, hA⟩, ⟨B, hB⟩), Subtype.ext hAB⟩

/-- The genuine Dirichlet inverse of the number-field ideal coefficients. -/
def idealInverse : ArithmeticFunction ℝ :=
  ArithmeticFunction.dirichletInverse (idealCoefficients K)
    (invertibleOfNonzero (by simp))

@[simp] theorem idealCoefficients_mul_inverse : idealCoefficients K * idealInverse K = 1 :=
  ArithmeticFunction.self_mul_dirichletInverse _ _

@[simp] theorem idealInverse_mul_coefficients : idealInverse K * idealCoefficients K = 1 :=
  ArithmeticFunction.dirichletInverse_mul_self _ _

theorem idealInverse_isMultiplicative : (idealInverse K).IsMultiplicative :=
  EulerCorrection.inverse_isMultiplicative _ _ (idealCoefficients_isMultiplicative K)
    (idealCoefficients_mul_inverse K)

@[simp] theorem idealInverse_one : idealInverse K 1 = 1 :=
  (idealInverse_isMultiplicative K).map_one

/-- The linear inverse coefficient is the negative of the ideal count. -/
theorem idealInverse_prime {p : ℕ} (hp : p.Prime) :
    idealInverse K p = -idealCoefficients K p := by
  have h := congrArg (fun a : ArithmeticFunction ℝ => a p) (idealCoefficients_mul_inverse K)
  have hp1 : p ≠ 1 := hp.ne_one
  nth_rw 1 [← pow_one p] at h
  rw [EulerCorrection.mul_apply_prime_pow _ _ hp] at h
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one,
    idealCoefficients_one, idealInverse_one, one_mul, mul_one,
    Nat.sub_zero, Nat.sub_self, ArithmeticFunction.one_apply_ne hp1] at h
  linarith

/-- Root counts as a real-valued arithmetic function. -/
abbrev realRootCounts (f : Polynomial ℤ) : ArithmeticFunction ℝ :=
  (RootArithmetic.rootCountingFunction f : ArithmeticFunction ℝ)

@[simp] theorem realRootCounts_apply (f : Polynomial ℤ) (n : ℕ) :
    realRootCounts f n = (PolynomialCongruences.rootCount f n : ℝ) := rfl

theorem realRootCounts_isMultiplicative (f : Polynomial ℤ) :
    (realRootCounts f).IsMultiplicative :=
  (RootArithmetic.rootCountingFunction_isMultiplicative f).natCast

/-- The canonical ideal correction for an integer polynomial. -/
def rootIdealCorrection (f : Polynomial ℤ) : ArithmeticFunction ℝ :=
  realRootCounts f * idealInverse K

@[simp] theorem rootIdealCorrection_mul_ideal (f : Polynomial ℤ) :
    rootIdealCorrection K f * idealCoefficients K = realRootCounts f := by
  rw [rootIdealCorrection, mul_assoc, idealInverse_mul_coefficients, mul_one]

theorem rootIdealCorrection_isMultiplicative (f : Polynomial ℤ) :
    (rootIdealCorrection K f).IsMultiplicative :=
  (realRootCounts_isMultiplicative f).mul (idealInverse_isMultiplicative K)

/-- First-order cancellation, with the exact norm-fiber coefficient. -/
theorem rootIdealCorrection_prime (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime) :
    rootIdealCorrection K f p = (PolynomialCongruences.rootCount f p : ℝ) -
      (Nat.card {I : Ideal (𝓞 K) // absNorm I = p} : ℝ) := by
  unfold rootIdealCorrection
  nth_rw 1 [← pow_one p]
  rw [EulerCorrection.mul_apply_prime_pow _ _ hp]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one,
    realRootCounts_apply, PolynomialCongruences.rootCount_one, Nat.cast_one,
    idealInverse_one, one_mul, mul_one, Nat.sub_zero, Nat.sub_self,
    idealInverse_prime K hp, idealCoefficients_apply_pos K hp.pos]
  ring

end Erdos975.PolynomialRootMean
