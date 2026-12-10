import Submission.RootMeanConvolution

/-!
# From number-field ideal counting to a root mean

This file makes the analytic endpoint of the general argument explicit. The
ordinary mean of the ideal-counting coefficients follows from Mathlib's
number-field ideal-counting theorem. Any absolutely summable Dirichlet
correction then transfers that ordinary mean to the root count.

The polynomial theorem is conditional on the coefficient convolution and its
summability. These hypotheses are proved for `X²+1` in `PolynomialRootMean`,
but are not asserted here for arbitrary irreducible polynomials.
-/

noncomputable section

open Filter Finset ArithmeticFunction Ideal NumberField
open scoped Topology nonZeroDivisors

namespace Erdos975.PolynomialRootMean

open PolynomialCongruences

/-- The ideal-counting coefficients, with the zero coefficient removed to fit
Mathlib's Dirichlet-convolution arithmetic functions. -/
def idealCoefficients (K : Type*) [Field K] [NumberField K] : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ),
    by simp⟩

theorem idealCoefficients_apply_pos (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 0 < n) :
    idealCoefficients K n = (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) := by
  simp [idealCoefficients, hn.ne']

/-- The ordinary mean of the Dedekind-zeta coefficients is its positive residue.
The proof uses the existing *ordinary* ideal-counting asymptotic. -/
theorem mean_idealCoefficients (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun N : ℕ => summatory (idealCoefficients K) N / (N : ℝ)) atTop
      (𝓝 (NumberField.dedekindZeta_residue K)) := by
  have h := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
    tendsto_natCast_atTop_atTop
  change Tendsto _ _ (𝓝 (NumberField.dedekindZeta_residue K)) at h
  apply h.congr
  intro N
  have hs : summatory (idealCoefficients K) N =
      ∑ n ∈ Ioc 0 N, (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) := by
    apply Finset.sum_congr rfl
    intro n hn
    exact idealCoefficients_apply_pos K (mem_Ioc.mp hn).1
  rw [hs]
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr 2
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by
      simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le N),
    ← Finset.card_preimage_eq_sum_card_image_eq
      (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

/-- The remaining analytic step in the general root-mean proof, with all
unproved algebraic/convergence input exposed as hypotheses. -/
theorem rootMean_of_idealConvolution (f : Polynomial ℤ)
    (K : Type*) [Field K] [NumberField K] (g : ArithmeticFunction ℝ)
    (hconv : ∀ n : ℕ, 0 < n →
      (rootCount f n : ℝ) = (g * idealCoefficients K) n)
    (hg : Summable (fun n : ℕ => |g n| / (n : ℝ))) :
    Tendsto (fun N : ℕ => rootSum f N / (N : ℝ)) atTop
      (𝓝 (NumberField.dedekindZeta_residue K * ∑' n : ℕ, g n / (n : ℝ))) := by
  have h := mean_dirichletConvolution (idealCoefficients K) g (mean_idealCoefficients K) hg
  apply h.congr
  intro N
  congr 1
  have hI : Ioc 0 N = Icc 1 N := by ext n; simp only [mem_Ioc, mem_Icc]; omega
  simp only [summatory, rootSum, hI]
  apply Finset.sum_congr rfl
  intro n hn
  exact (hconv n (by have := (mem_Icc.mp hn).1; omega)).symm

/-- A positive value of the summable correction gives the requested strictly
positive ordinary mean. No nonnegativity of the correction coefficients is needed. -/
theorem exists_pos_rootMean_of_idealConvolution (f : Polynomial ℤ)
    (K : Type*) [Field K] [NumberField K] (g : ArithmeticFunction ℝ)
    (hconv : ∀ n : ℕ, 0 < n →
      (rootCount f n : ℝ) = (g * idealCoefficients K) n)
    (hg : Summable (fun n : ℕ => |g n| / (n : ℝ)))
    (hpos : 0 < ∑' n : ℕ, g n / (n : ℝ)) :
    ∃ κ : ℝ, 0 < κ ∧
      Tendsto (fun N : ℕ => rootSum f N / (N : ℝ)) atTop (𝓝 κ) :=
  ⟨_, mul_pos (NumberField.dedekindZeta_residue_pos K) hpos,
    rootMean_of_idealConvolution f K g hconv hg⟩

end Erdos975.PolynomialRootMean
