import Submission.PNDef
import Submission.PNMellinKernel

/-!
# The smoothed Perron formula

Expand the Dirichlet series inside the Mellin integral. Absolute convergence
on the line and integrability of the Mellin kernel justify integrating the
series termwise. Inverting at `n / x` then gives a finite sum.
-/

set_option autoImplicit false
noncomputable section
namespace E970.PN
open MeasureTheory Real

namespace MellinPerron

private def piece (a : ℕ → ℂ) (x c : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (x : ℂ) ^ (Line c t) * LSeries.term a (Line c t) n * kernel (Line c t)

variable {x c : ℝ} {a : ℕ → ℂ}

private lemma continuous_piece (hx : 0 < x) (hc : 1 < c) (a : ℕ → ℂ) (n : ℕ) :
    Continuous (piece a x c n) := by
  have h₁ : Continuous (fun t ↦ (x : ℂ) ^ (Line c t)) :=
    (line_continuous c).const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have h₂ : Continuous (fun s ↦ LSeries.term a s n) :=
    continuous_iff_continuousAt.mpr fun s ↦ (LSeries.hasDerivAt_term a n s).continuousAt
  exact (h₁.mul (h₂.comp (line_continuous c))).mul (kernel_continuous hc)

private lemma norm_piece (hx : 0 < x) (c : ℝ) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖piece a x c n t‖ = x ^ c * ‖LSeries.term a c n‖ * ‖kernel (Line c t)‖ := by
  simp only [piece, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    LSeries.norm_term_eq, line_re, Complex.ofReal_re]

private lemma sum_integrals (hx : 0 < x) (hc : 1 < c) (ha : Small a) :
    HasSum (fun n ↦ ∫ t : ℝ, piece a x c n t)
      (∫ t : ℝ, integrand (LSeries a) x (Line c t)) := by
  have hs := (summable_term ha (s := c) hc).norm
  refine hasSum_integral_of_dominated_convergence
    (fun n t ↦ x ^ c * ‖LSeries.term a c n‖ * ‖kernel (Line c t)‖)
    (fun n ↦ (continuous_piece hx hc a n).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · exact fun n ↦ Filter.Eventually.of_forall fun t ↦ (norm_piece hx c a n t).le
  · exact Filter.Eventually.of_forall fun t ↦ (hs.mul_left (x ^ c)).mul_right _
  · simp_rw [tsum_mul_right]
    exact (kernel_integrable hc).norm.const_mul _
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    have hsum := (summable_term ha (s := Line c t) (by rwa [line_re])).hasSum
    rw [integrand, div_eq_mul_one_div]
    exact (hsum.mul_left ((x : ℂ) ^ (Line c t))).mul_right (kernel (Line c t))

private lemma eval_piece (hx : 0 < x) (hc : 1 < c) (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    (1 / (2 * π : ℂ)) * (∫ t : ℝ, piece a x c n t) =
      a n * ↑(max (1 - (n : ℝ) / x) 0) := by
  have hy : 0 < (n : ℝ) / x := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx
  have heq (t : ℝ) : piece a x c n t =
      a n * ((↑((n : ℝ) / x) : ℂ) ^ (-Line c t) * kernel (Line c t)) := by
    rw [piece, LSeries.term_of_ne_zero hn, Complex.cpow_neg, Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) hx.le, Complex.ofReal_natCast, inv_div]
    ring
  simp_rw [heq]
  rw [integral_const_mul, mul_left_comm, inverse_cutoff hc hy]

end MellinPerron

open MellinPerron

theorem mellin_formula : MellinFormula := by
  intro x c hx hc a ha
  have h := (sum_integrals hx hc ha).mul_left (1 / (2 * π : ℂ))
  rw [← h.tsum_eq, tsum_eq_sum (s := seg x) ?_, ramp]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn₀, hnx⟩ := mem_seg.mp hn
    rw [eval_piece hx hc a hn₀.ne', max_eq_left (sub_nonneg.mpr ((div_le_one hx).mpr hnx))]
    push_cast
    rfl
  · intro n hn
    by_cases hn₀ : n = 0
    · simp [hn₀, piece]
    have hnx : x < (n : ℝ) := lt_of_not_ge fun hle ↦
      hn (mem_seg.mpr ⟨Nat.pos_of_ne_zero hn₀, hle⟩)
    rw [eval_piece hx hc a hn₀, max_eq_right (sub_nonpos.mpr ((one_le_div hx).mpr hnx.le))]
    simp

end E970.PN
