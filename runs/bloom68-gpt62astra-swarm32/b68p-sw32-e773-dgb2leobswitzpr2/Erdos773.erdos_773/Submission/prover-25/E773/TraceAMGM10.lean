import Submission.E773.IntegratedAliasTail

/-! # Diagonal bounds for the four-point Haar correlation

Pairing opposite corners of the parallelogram gives two squared-norm correlations:
its diagonals have displacements `b + w` and `w - b`. Translating the base point
of the second diagonal by `b` puts both correlations in the same integral form.
-/

namespace E773.TraceAMGM10

open MeasureTheory
open scoped ComplexConjugate

@[fun_prop] theorem continuous_W (N : ℕ) (z : RF) (g : ℤ) : Continuous (W N z g) :=
  continuous_hat N (AliasTail.derivative z g)

private theorem four_factor_amgm (p q r s : ℂ) :
    ‖p * conj q * conj r * s‖ ≤ (‖p‖ ^ 2 * ‖s‖ ^ 2 + ‖q‖ ^ 2 * ‖r‖ ^ 2) / 2 := by
  rw [le_div_iff₀ (by norm_num)]
  simpa only [norm_mul, Complex.norm_conj, mul_pow, mul_comm, mul_left_comm, mul_assoc]
    using two_mul_le_add_sq (‖p‖ * ‖s‖) (‖q‖ * ‖r‖)

/-- The norm of the Haar correlation is bounded by the average of the two diagonal energies. -/
theorem norm_corr_le (f : T → ℂ) (hf : Continuous f) (b w : T) :
    ‖∫ x : T, f x * conj (f (x + b)) * conj (f (x + w)) * f (x + b + w)‖ ≤
      (∫ x : T, ‖f x‖ ^ 2 * ‖f (x + (b + w))‖ ^ 2) / 2 +
      (∫ x : T, ‖f x‖ ^ 2 * ‖f (x + (w - b))‖ ^ 2) / 2 := by
  let E (v x : T) : ℝ := ‖f x‖ ^ 2 * ‖f (x + v)‖ ^ 2
  have hE (v : T) : Integrable (E v) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    dsimp only [E]
    fun_prop
  have hshift := (hE (w - b)).comp_add_right b
  calc
    _ ≤ ∫ x : T, (E (b + w) x + E (w - b) (x + b)) / 2 := by
      refine norm_integral_le_of_norm_le (((hE (b + w)).add hshift).div_const 2)
        (ae_of_all _ fun x => ?_)
      dsimp only [E]
      rw [show x + b + (w - b) = x + w by abel, ← add_assoc x b w]
      exact four_factor_amgm _ _ _ _
    _ = _ := by
      rw [integral_div, integral_add (hE (b + w)) hshift,
        integral_add_right_eq_self (E (w - b)) b, add_div]

/-- Real-part version for the transposed trace. -/
theorem re_corr_le (f : T → ℂ) (hf : Continuous f) (b w : T) :
    (∫ x : T, f x * conj (f (x + b)) * conj (f (x + w)) * f (x + b + w)).re ≤
      (∫ x : T, ‖f x‖ ^ 2 * ‖f (x + (b + w))‖ ^ 2) / 2 +
      (∫ x : T, ‖f x‖ ^ 2 * ‖f (x + (w - b))‖ ^ 2) / 2 :=
  (Complex.re_le_norm _).trans (norm_corr_le f hf b w)

/-- At `b = 0` the correlation itself is the complex cast of the real diagonal energy.
The pointwise identity and the cast of the integral do not require continuity. -/
theorem corr_zero (f : T → ℂ) (w : T) :
    (∫ x : T, f x * conj (f (x + 0)) * conj (f (x + w)) * f (x + 0 + w)) =
      Complex.ofReal (∫ x : T, ‖f x‖ ^ 2 * ‖f (x + w)‖ ^ 2) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [add_zero, Complex.ofReal_mul, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
  rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self]

end E773.TraceAMGM10
