import Submission.Proof.SmallAP128Kernel
import Submission.Proof.SmallAP128Siegel

/-! Arithmetic Perron interchange. Unlike the scalar kernel, these statements
are for the actual Mangoldt measure and the logarithmic derivative of the
continued L-function. No values at a pole are used on the integration line. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter MeasureTheory DirichletCharacter Kernel
open scoped ArithmeticFunction Topology Classical Interval
noncomputable section

def onLine (c t : ℝ) : ℂ := (c:ℂ)+(t:ℂ)*Complex.I

def perronIntegral (F : ℂ → ℂ) (x c T : ℝ) := ((2*π:ℝ):ℂ)⁻¹ * ∫ t in -T..T, F (onLine c t)*perronIntegrand x c t

/-- Interchange on a vertical line of absolute convergence; arbitrary complex
coefficients, without a finite-support approximation or a Perron axiom. -/
theorem arithmetic_perron (f : ℕ → ℂ) (f0 : f 0=0) {x c : ℝ} (xp : 0 < x) (cp : 0 < c) (hs : LSeriesSummable f (c:ℂ)) (T : ℝ) :
    HasSum (fun n : ℕ => f n*truncatedPerronKernel (x/n) c T) (perronIntegral (LSeries f) x c T) := by
  let F := fun n t => LSeries.term f (onLine c t) n * perronIntegrand x c t
  have re (t : ℝ) : (onLine c t).re=c := by simp [onLine]
  have nrm (n : ℕ) (t : ℝ) : ‖LSeries.term f (onLine c t) n‖=‖LSeries.term f (c:ℂ) n‖ := by simp only [LSeries.norm_term_eq,Complex.ofReal_re,re]
  have lim (t : ℝ) : HasSum (fun n => F n t) (LSeries f (onLine c t)*perronIntegrand x c t) := by
    have st : LSeriesSummable f (onLine c t) := Summable.of_norm ((hs.norm).congr (fun n => (nrm n t).symm))
    exact st.hasSum.mul_right _
  have cont (n : ℕ) : Continuous (F n) := by
    rcases eq_or_ne n 0 with rfl|nz
    · simpa only [F,LSeries.term_zero,zero_mul] using (continuous_const (y:=(0:ℂ)) : Continuous fun _ : ℝ => (0:ℂ))
    · apply Continuous.mul _ (continuous_perronIntegrand xp.ne' cp.ne'); simp only [LSeries.term_of_ne_zero nz]; apply continuous_const.div
      · exact (continuous_iff_continuousAt.mpr fun _ => continuousAt_const_cpow (Nat.cast_ne_zero.mpr nz : (n:ℂ)≠0)).comp (by unfold onLine; fun_prop)
      · intro _; exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr nz))
  let B := x^c/c; have bp : 0 ≤ B := by dsimp [B]; positivity
  have bnd (n : ℕ) (t : ℝ) : ‖F n t‖ ≤  ‖LSeries.term f (c:ℂ) n‖*B := by
    rw [show ‖F n t‖=‖LSeries.term f (onLine c t) n‖*‖perronIntegrand x c t‖ from norm_mul ..,nrm,norm_perronIntegrand xp c t]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact div_le_div_of_nonneg_left (rpow_nonneg xp.le _) cp (Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg t]))
  have intsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ:=volume) (a:= -T) (b:=T) (F:=F) (fun n (_ : ℝ) => ‖LSeries.term f (c:ℂ) n‖*B)
      (fun n => (cont n).aestronglyMeasurable) (fun n => ae_of_all _ (fun t _ => bnd n t)) (ae_of_all _ (fun _ _ => hs.norm.mul_right B)) intervalIntegrable_const (ae_of_all _ (fun t _ => lim t))
  have eqn : (fun n : ℕ => f n*truncatedPerronKernel (x/n) c T) = fun n : ℕ => ((2*π:ℝ):ℂ)⁻¹ * ∫ t in -T..T,F n t := by
    funext n
    rcases eq_or_ne n 0 with rfl|nz
    · simp [F,f0]
    · have step (t : ℝ) : F n t=f n*perronIntegrand (x/n) c t := by
        dsimp only [F,perronIntegrand,onLine]; rw [LSeries.term_of_ne_zero nz,Complex.ofReal_div,Complex.ofReal_natCast,←Complex.ofReal_natCast n,Complex.div_cpow_ofReal_nonneg xp.le (Nat.cast_nonneg n)]; ring
      simp only [step,intervalIntegral.integral_const_mul,truncatedPerronKernel]; ring
  rw [eqn]; exact intsum.mul_left _

def lambdaChar {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) := χ n*(Λ n:ℂ)

/-- χ may be principal. The logarithmic derivative is of `LFunction`, not a
`tsum` evaluated outside the absolute domain. -/
theorem mangoldt_perron {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x c : ℝ} (xp : 0 < x) (cp : 1 < c) (T : ℝ) :
    HasSum (fun n : ℕ => lambdaChar χ n*truncatedPerronKernel (x/n) c T)
      (perronIntegral (fun s => -deriv χ.LFunction s/χ.LFunction s) x c T) := by
  have h := arithmetic_perron (lambdaChar χ) (by simp [lambdaChar]) xp (one_pos.trans cp) (χ.LSeriesSummable_twist_vonMangoldt (s:=(c:ℂ)) cp) T
  convert h using 1; unfold perronIntegral; congr 1; apply intervalIntegral.integral_congr; intro t _
  have re : 1<(onLine c t).re := by simpa [onLine] using cp
  dsimp only; rw [show LSeries (lambdaChar χ) (onLine c t)= _ from χ.LSeries_twist_vonMangoldt_eq re,χ.deriv_LFunction_eq_deriv_LSeries re,χ.LFunction_eq_LSeries re]

end
end Erdos970.Research.SmallAP128
