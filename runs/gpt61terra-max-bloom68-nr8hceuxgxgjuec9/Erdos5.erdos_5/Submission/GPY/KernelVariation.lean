import Submission.GPY.FactorLipschitz
import Submission.GPY.PrimeMertens
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Variation of the prime Euler kernels

On the closed right half-plane, the kernel `p^(-1-s)` is uniformly
Lipschitz at zero, with constant `2 log(p)/p`.  The bound is global in the
imaginary direction and uses only elementary exponential estimates.  Combined
with the compact-polydisk factor estimate, this will control the dependence
of normalized Euler factors on shrinking frequencies.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators
set_option maxHeartbeats 5000000
namespace GPY.KernelVariation
open GPY.MassEulerAnalytic GPY.FactorLipschitz GPY.UniformEulerFactors

/-- The exponential is globally Lipschitz at zero on the closed left
half-plane, with a harmless factor two. -/
theorem norm_exp_sub_one_le_of_re_nonpos (z : ℂ) (hz : z.re ≤ 0) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
  let A : ℝ := Real.exp z.re
  let E : ℂ := Complex.exp (Complex.I * (z.im : ℂ))
  have hA0 : 0 ≤ A := (Real.exp_pos _).le
  have hA1 : A ≤ 1 := Real.exp_le_one_iff.mpr hz
  have hAerr : |A - 1| ≤ -z.re := by
    have h := Real.add_one_le_exp z.re
    rw [abs_of_nonpos (by linarith)]
    dsimp [A] at *
    linarith
  have hE : ‖E - 1‖ ≤ |z.im| := by
    simpa only [E, Real.norm_eq_abs] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := z.im))
  have hdecomp : Complex.exp z - 1 = (A : ℂ) * (E - 1) + ((A - 1 : ℝ) : ℂ) := by
    have hz' : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
      rw [mul_comm]
      exact (Complex.re_add_im z).symm
    rw [hz', Complex.exp_add, ← Complex.ofReal_exp]
    dsimp [A, E]
    push_cast
    ring
  rw [hdecomp]
  calc
    _ ≤ ‖(A : ℂ) * (E - 1)‖ + ‖((A - 1 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = A * ‖E - 1‖ + |A - 1| := by
      rw [norm_mul, Complex.norm_of_nonneg hA0, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |z.im| + (-z.re) := by
      have hmul : A * ‖E - 1‖ ≤ |z.im| := by
        calc
          _ ≤ 1 * ‖E - 1‖ := mul_le_mul_of_nonneg_right hA1 (norm_nonneg _)
          _ ≤ _ := by simpa using hE
      linarith
    _ ≤ 2 * ‖z‖ := by
      have hi := Complex.abs_im_le_norm z
      have hr := Complex.abs_re_le_norm z
      rw [abs_of_nonpos hz] at hr
      linarith

/-- The prime kernel is an inverse prime times an exponential. -/
theorem kernel_eq_exp {p : ℕ} (hp : p.Prime) (s : ℂ) :
    GPY.MassEulerAnalytic.kernel p s =
      ((1 / (p : ℝ) : ℝ) : ℂ) * Complex.exp (-(s * (Real.log (p : ℝ) : ℂ))) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpR : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  unfold GPY.MassEulerAnalytic.kernel
  have he : -(1 + s) = (-1 : ℂ) + -s := by ring
  have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hpR).symm
  have hbase : ((1 / (p : ℝ) : ℝ) : ℂ) = (p : ℂ)⁻¹ := by
    simp only [one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [he, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one,
    Complex.cpow_def_of_ne_zero hp0, hlog, hbase]
  congr 2
  ring

/-- Uniform variation of the prime kernel at zero, with no bound on the
imaginary part. -/
theorem norm_kernel_sub_zero_le {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖GPY.MassEulerAnalytic.kernel p s - GPY.MassEulerAnalytic.kernel p 0‖ ≤
      2 * ‖s‖ * (Real.log (p : ℝ) / (p : ℝ)) := by
  let L : ℝ := Real.log (p : ℝ)
  have hL : 0 ≤ L := Real.log_natCast_nonneg p
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let z : ℂ := -(s * (L : ℂ))
  have hz : z.re ≤ 0 := by
    simp only [z, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact neg_nonpos.mpr (mul_nonneg hs hL)
  have hnormz : ‖z‖ = ‖s‖ * L := by
    simp only [z, norm_neg, norm_mul, Complex.norm_of_nonneg hL]
  have hexp := norm_exp_sub_one_le_of_re_nonpos z hz
  have heq : GPY.MassEulerAnalytic.kernel p s - GPY.MassEulerAnalytic.kernel p 0 =
      ((1 / (p : ℝ) : ℝ) : ℂ) * (Complex.exp z - 1) := by
    rw [kernel_eq_exp hp s, kernel_eq_exp hp 0]
    simp only [zero_mul, neg_zero, Complex.exp_zero, mul_one, z, L, mul_sub]
  rw [heq, norm_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ 1 / (p : ℝ))]
  calc
    _ ≤ (1 / (p : ℝ)) * (2 * ‖z‖) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 2 * ‖s‖ * (Real.log (p : ℝ) / (p : ℝ)) := by
      rw [hnormz]
      dsimp [L]
      ring

#print axioms norm_exp_sub_one_le_of_re_nonpos
#print axioms kernel_eq_exp
#print axioms norm_kernel_sub_zero_le
end GPY.KernelVariation
