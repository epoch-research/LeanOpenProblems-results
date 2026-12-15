import Submission.GPY.PerronError
import Submission.GPY.PrimeReciprocal

/-!
# A real-axis Dirichlet bound for the von Mangoldt coefficients

An elementary logarithm-to-power inequality and the already verified zeta
pole bound give `∑ Λ(n)/n^(1+a) ≪ a⁻²` for `0 < a ≤ 1`.  This does not
use any zero-free region or prime number theorem.  It controls the far part
of the arithmetic Perron truncation error.
-/

open Complex Real Set Filter MeasureTheory Finset
open scoped Topology BigOperators LSeries.notation ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.PerronZetaBound
open GPY.PrimeReciprocal

/-- On the positive real line, the zeta Dirichlet series is the real
p-series. -/
theorem real_zeta_eq_pseries (s : ℝ) (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re = ∑' n : ℕ, ((n : ℝ) ^ s)⁻¹ := by
  have hsc : 1 < (s : ℂ).re := by simpa using hs
  rw [zeta_eq_tsum_one_div_nat_cpow hsc,
    Complex.re_tsum (Complex.summable_one_div_nat_cpow.mpr hsc)]
  apply tsum_congr
  intro n
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
  simp only [one_div, ← Complex.ofReal_inv, Complex.ofReal_re]

/-- The von Mangoldt Dirichlet series on a real line is a nonnegative,
summable real series. -/
theorem summable_mangoldt_real (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => Λ n / (n : ℝ) ^ s) := by
  have h := (summable_norm_iff.mpr
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (s : ℂ)) (by simpa using hs)))
  apply h.congr
  intro n
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [hn, if_false, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- Elementary majorization of one von Mangoldt term by a less singular
zeta term. -/
theorem mangoldt_term_le_pseries (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Λ n / (n : ℝ) ^ (1 + a) ≤
      (2 / a) * ((n : ℝ) ^ (1 + a / 2))⁻¹ := by
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow (by linarith : (1 : ℝ) + a / 2 ≠ 0)]
  · have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hp1 : 0 < (n : ℝ) ^ (1 + a) := Real.rpow_pos_of_pos hnr _
    have hp2 : 0 < (n : ℝ) ^ (1 + a / 2) := Real.rpow_pos_of_pos hnr _
    have hsmall : 0 < a / 2 := by linarith
    have hlog := (ArithmeticFunction.vonMangoldt_le_log (n := n)).trans
      (Real.log_natCast_le_rpow_div n hsmall)
    have hp : (n : ℝ) ^ (1 + a) = (n : ℝ) ^ (a / 2) * (n : ℝ) ^ (1 + a / 2) := by
      rw [← Real.rpow_add hnr]
      congr 1
      ring
    have h := div_le_div_of_nonneg_right hlog hp1.le
    have heq : ((n : ℝ) ^ (a / 2) / (a / 2)) / (n : ℝ) ^ (1 + a) =
        (2 / a) * ((n : ℝ) ^ (1 + a / 2))⁻¹ := by
      rw [hp]
      field_simp
      <;> ring
    exact h.trans_eq heq

/-- Uniform real-axis bound for the Dirichlet mass of the von Mangoldt
function near the pole. -/
theorem exists_mangoldt_dirichlet_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      (∑' n : ℕ, Λ n / (n : ℝ) ^ (1 + a)) ≤ C / a ^ 2 := by
  obtain ⟨C, hC, hζ⟩ := zeta_real_pole_upper
  refine ⟨4 * C, by linarith, ?_⟩
  intro a ha ha1
  have hhalf : 0 < a / 2 := by linarith
  have hhalf1 : a / 2 ≤ 1 := by linarith
  have hs : 1 < 1 + a / 2 := by linarith
  have hps : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + a / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hs
  have hm := summable_mangoldt_real (1 + a) (by linarith)
  have hmain := Summable.tsum_le_tsum (mangoldt_term_le_pseries a ha) hm (hps.mul_left (2 / a))
  rw [tsum_mul_left, ← real_zeta_eq_pseries (1 + a / 2) hs] at hmain
  have hζbound := hζ (a / 2) hhalf hhalf1
  calc
    _ ≤ (2 / a) * (riemannZeta (((1 + a / 2 : ℝ) : ℂ))).re := hmain
    _ ≤ (2 / a) * (C / (a / 2)) := mul_le_mul_of_nonneg_left hζbound (by positivity)
    _ = 4 * C / a ^ 2 := by ring

#print axioms real_zeta_eq_pseries
#print axioms summable_mangoldt_real
#print axioms mangoldt_term_le_pseries
#print axioms exists_mangoldt_dirichlet_bound
end GPY.PerronZetaBound
