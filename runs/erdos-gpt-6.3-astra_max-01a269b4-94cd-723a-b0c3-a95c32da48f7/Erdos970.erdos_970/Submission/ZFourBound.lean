import Submission.ZFourInv

/-!
# Size of the Fourier coefficients

For `|h| ≤ p/2`, the chord from 1 to the `h`-th root of unity has length
`2 |sin (π h/p)|`. Jordan's inequality bounds this below by `4 |h|/p`;
we need only `|h|/p`. The geometric sum then gives a bound independent of
the length of the interval, even when it runs through many periods.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip.Four
open Finset Real ZMod

variable {p : ℕ} [NeZero p]

private lemma chord (h : ℤ) (hh : h.natAbs ≤ p / 2) :
    (h.natAbs:ℝ) / p ≤ ‖stdAddChar (h:ZMod p) - 1‖ := by
  have hp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  let θ := π * ((h:ℝ) / p)
  have hθ : |θ| = π * ((h.natAbs:ℝ) / p) := by
    simp only [θ, abs_mul, abs_div, abs_of_pos pi_pos, abs_of_pos hp,
      Nat.cast_natAbs, Int.cast_abs]
  have hle : |θ| ≤ π / 2 := by
    rw [hθ, ← mul_one_div π 2]
    apply mul_le_mul_of_nonneg_left _ pi_pos.le
    rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ) < 2), one_mul]
    exact_mod_cast (show h.natAbs * 2 ≤ p by omega)
  have hs := mul_abs_le_abs_sin hle
  rw [hθ, ← mul_assoc, div_mul_cancel₀ _ pi_pos.ne'] at hs
  have he : 2 * (π:ℂ) * Complex.I * h / p = Complex.I * ((2 * θ : ℝ):ℂ) := by
    dsimp [θ]
    push_cast
    ring
  rw [stdAddChar_coe, he, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * θ / 2 = θ by ring, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hs, div_nonneg (Nat.cast_nonneg (α := ℝ) h.natAbs) hp.le]

/-- Multiply through by the chord before taking norms. -/
private lemma geom_bound (z : ℂ) (hz : ‖z‖ = 1) (N : ℕ) :
    ‖∑ j ∈ Ioc 0 N, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
  have hI : Ioc 0 N = Ico 1 (N+1) := (Ico_succ_succ_eq_Ioc 0 N).symm
  rw [hI, ← norm_mul, geom_sum_Ico_mul z (by omega)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, norm_pow, hz, one_pow, one_pow]
  norm_num

lemma coeff_bound (N : ℕ) {a : ZMod p} (ha : a ≠ 0) :
    ‖coeff N a‖ ≤ 2 / (a.valMinAbs.natAbs:ℝ) := by
  have ha' : 0 < (a.valMinAbs.natAbs:ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (mt a.valMinAbs_eq_zero.mp ha))
  -- Take the least absolute representative of the negative frequency,
  -- so the chord estimate also covers the order-two character.
  have h : (a.valMinAbs.natAbs:ℝ) / p ≤ ‖stdAddChar (-a) - 1‖ := by
    simpa only [coe_valMinAbs, natAbs_valMinAbs_neg] using
      chord (p := p) (-a).valMinAbs (-a).natAbs_valMinAbs_le
  rw [coeff, norm_div, Complex.norm_natCast, le_div_iff₀ ha', div_mul_eq_mul_div, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
  exact geom_bound _ (by rw [stdAddChar_apply, Circle.norm_coe]) N

lemma wave_bound (N m : ℕ) (r : ℤ) {a : ZMod p} (ha : a ≠ 0) :
    ‖wave N m r a‖ ≤ 2 / (a.valMinAbs.natAbs:ℝ) := by
  rw [wave, norm_mul, stdAddChar_apply, Circle.norm_coe, mul_one]
  exact coeff_bound N ha

end E970.Zip.Four
