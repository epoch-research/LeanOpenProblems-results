import Submission.PolynomialRootField
import Submission.IdealRootMean
import Submission.RootSquareConvolution
import Submission.CharacterRootMean
import Submission.RootMean

/-!
# An unconditional ordinary mean of quadratic polynomial congruence roots

For the integer-divisibility root count used in `PolynomialCongruences`,

`(∑ q ∈ Icc 1 N, ρ_{X²+1}(q)) / N → 3 / (2π)`.

The proof includes the singular prime two. It uses the exact Dirichlet
convolution `ρ = squareLift μ * (ζ * χ₄)`, a direct ordinary-mean proof for
`ζ * χ₄`, and the absolutely summable convolution transfer theorem. No
Tauberian converse is assumed. Integer translations give the same result for
`(X + a)² + 1`, and the logarithmic mean follows from the independently proved
Abel summation theorem in `RootMean`.

This file does not assert the ordinary mean theorem for every irreducible
integer polynomial, nor the balanced-divisor asymptotic of Erdős 975.
-/

noncomputable section

open Filter Finset ArithmeticFunction Polynomial
open scoped Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Erdos975.PolynomialRootMean

open PolynomialCongruences RootArithmetic

/-- The quadratic example is monic. -/
theorem gaussianPolynomial_monic : gaussianPolynomial.Monic := by
  simpa only [gaussianPolynomial, Polynomial.C_1] using
    Polynomial.monic_X_pow_add_C (1 : ℤ) (by decide : 2 ≠ 0)

@[simp] theorem gaussianPolynomial_natDegree : gaussianPolynomial.natDegree = 2 := by
  simpa only [gaussianPolynomial, Polynomial.C_1] using
    (Polynomial.natDegree_X_pow_add_C (R := ℤ) (n := 2) (r := 1))

/-- This is genuinely an irreducible, nonconstant example of the requested theorem. -/
theorem gaussianPolynomial_irreducible : Irreducible gaussianPolynomial := by
  apply (gaussianPolynomial_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by simp) (by simp)).mpr
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  have h := (Polynomial.mem_roots gaussianPolynomial_monic.ne_zero).mp hx
  simp only [Polynomial.IsRoot.def, gaussianPolynomial, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at h
  nlinarith [sq_nonneg x]

/-- Evaluation of the absolutely convergent Möbius series at two. -/
theorem tsum_moebius_div_sq :
    (∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  have h := LSeries_one_mul_Lseries_moebius (s := (2 : ℂ)) (by norm_num)
  simp only [LSeries, LSeries.term_of_ne_zero' (by norm_num : (2 : ℂ) ≠ 0),
    Pi.one_apply, Complex.cpow_two] at h
  have hz : (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ 2) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_tsum] using
      congrArg (fun x : ℝ => (x : ℂ)) hasSum_zeta_two.tsum_eq
  have hm : (∑' n : ℕ, (μ n : ℂ) / (n : ℂ) ^ 2) =
      (((∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    simp only [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_pow,
      Complex.ofReal_natCast]
  rw [hz, hm] at h
  have hr : (Real.pi ^ 2 / 6) * (∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2) = 1 := by
    exact_mod_cast h
  apply (eq_div_iff (pow_ne_zero _ Real.pi_ne_zero)).mpr
  nlinarith

/-- The correction factor at one is `1 / ζ(2)`, in particular strictly positive. -/
theorem tsum_squareLift_moebius_div :
    (∑' n : ℕ, (squareLift μ n : ℝ) / (n : ℝ)) = 6 / Real.pi ^ 2 := by
  rw [← (Nat.pow_left_injective (by decide : 2 ≠ 0)).tsum_eq]
  · simp only [squareLift_apply_sq, Nat.cast_pow]
    exact tsum_moebius_div_sq
  · intro n hn
    by_contra h
    have hns : ¬IsSquare n := by
      rintro ⟨a, rfl⟩
      exact h ⟨a, pow_two a⟩
    exact hn (by simp [squareLift_apply_of_not_isSquare _ hns])

/-- **Ordinary mean for `X² + 1`**. The constant is explicit and positive. -/
theorem rootMean_X_sq_add_one :
    Tendsto (fun N : ℕ => rootSum (X ^ 2 + 1 : Polynomial ℤ) N / (N : ℝ))
      atTop (𝓝 (3 / (2 * Real.pi))) := by
  have ha : Tendsto (fun N : ℕ =>
      summatory (((ζ : ArithmeticFunction ℤ) * chiFour : ArithmeticFunction ℤ) :
        ArithmeticFunction ℝ) N / (N : ℝ)) atTop (𝓝 (Real.pi / 4)) := by
    simpa only [ArithmeticFunction.intCoe_mul, ArithmeticFunction.coe_coe,
      mul_comm (ζ : ArithmeticFunction ℝ) (chiFour : ArithmeticFunction ℝ)] using
      mean_chiFour_mul_zeta
  have h := mean_dirichletConvolution
    (((ζ : ArithmeticFunction ℤ) * chiFour : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)
    ((squareLift μ : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) ha
    (by simpa only [ArithmeticFunction.intCoe_apply] using summable_abs_squareLift_moebius_div)
  simp only [ArithmeticFunction.intCoe_apply] at h
  rw [tsum_squareLift_moebius_div] at h
  have hc : Real.pi / 4 * (6 / Real.pi ^ 2) = 3 / (2 * Real.pi) := by
    field_simp
    ring
  rw [hc] at h
  apply h.congr
  intro N
  rw [← ArithmeticFunction.intCoe_mul, ← gaussianRoots_eq_squareLift_moebius_mul]
  have hI : Ioc 0 N = Icc 1 N := by ext n; simp only [mem_Ioc, mem_Icc]; omega
  simp only [summatory, rootSum, ArithmeticFunction.intCoe_apply, gaussianRoots_apply,
    Int.cast_natCast, gaussianPolynomial, hI]

/-- The existential positive-mean formulation for the irreducible quadratic `X²+1`. -/
theorem exists_pos_rootMean_X_sq_add_one :
    ∃ κ : ℝ, 0 < κ ∧
      Tendsto (fun N : ℕ => rootSum (X ^ 2 + 1 : Polynomial ℤ) N / (N : ℝ))
        atTop (𝓝 κ) :=
  ⟨3 / (2 * Real.pi), by positivity, rootMean_X_sq_add_one⟩

/-- Every integer translate has exactly the same ordinary root mean. -/
theorem rootMean_translated_X_sq_add_one (a : ℤ) :
    Tendsto (fun N : ℕ =>
      rootSum ((X + C a) ^ 2 + 1 : Polynomial ℤ) N / (N : ℝ))
        atTop (𝓝 (3 / (2 * Real.pi))) := by
  have heq (n : ℕ) : rootCount ((X + C a) ^ 2 + 1 : Polynomial ℤ) n =
      rootCount (X ^ 2 + 1 : Polynomial ℤ) n := by
    have h := rootCount_comp_X_add_C (X ^ 2 + 1 : Polynomial ℤ) a n
    rw [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp] at h
    exact h
  exact rootMean_X_sq_add_one.congr fun N => by simp only [rootSum, heq]

/-- The corresponding logarithmic mean, now unconditional in this example. -/
theorem harmonicRootMean_X_sq_add_one :
    Tendsto (fun N : ℕ => harmonicRootSum (X ^ 2 + 1 : Polynomial ℤ) N /
      Real.log (N : ℝ)) atTop (𝓝 (3 / (2 * Real.pi))) :=
  RootMean.harmonicRootSum_tendsto_of_rootMean _ _ rootMean_X_sq_add_one

end Erdos975.PolynomialRootMean
