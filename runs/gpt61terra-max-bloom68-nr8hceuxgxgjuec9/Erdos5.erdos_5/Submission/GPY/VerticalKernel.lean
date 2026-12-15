import Submission.GPY.MellinInversion

/-!
# Absolute integrability of logarithmic-weight vertical kernels

For a positive vertical line and positive logarithmic degree, each kernel
in GPY's Mellin inversion is continuous and absolutely integrable.  Its
integral is exactly Mathlib's inverse Mellin transform.  This supplies the
finite-sum interchange needed before any infinite Euler-product argument.
-/

open Complex Filter Set MeasureTheory Asymptotics Real
open scoped Topology
namespace GPY.VerticalKernel
open GPY.MellinLog

/-- The vertical-line integrand for a truncated log power. -/
noncomputable def kernel (m : ℕ) (c x t : ℝ) : ℂ :=
  (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
    (((c : ℂ) + (t : ℂ) * Complex.I)⁻¹) ^ (m + 1)

theorem kernel_continuous (m : ℕ) (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    Continuous (kernel m c x) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hline : Continuous (fun t : ℝ => (c : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hne : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro t ht
    have := congrArg Complex.re ht
    simp at this
    linarith
  have hcpow : Continuous (fun t : ℝ => (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) :=
    hline.neg.const_cpow (Or.inl hx0)
  have hinv : Continuous (fun t : ℝ => (((c : ℂ) + (t : ℂ) * Complex.I)⁻¹) ^ (m + 1)) :=
    (hline.inv₀ hne).pow _
  exact hcpow.mul hinv

theorem norm_kernel (m : ℕ) (c x t : ℝ) (hx : 0 < x) :
    ‖kernel m c x t‖ = x ^ (-c) *
      ‖(((c : ℂ) + (t : ℂ) * Complex.I)⁻¹) ^ (m + 1)‖ := by
  rw [kernel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- Absolute integrability for positive log degree. -/
theorem kernel_integrable (m : ℕ) (hm : 0 < m) (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    Integrable (kernel m c x) := by
  have hinv := verticalIntegrable_inv_pow m hm c hc
  change Integrable (fun t : ℝ => (((c : ℂ) + (t : ℂ) * Complex.I)⁻¹) ^ (m + 1)) at hinv
  apply (hinv.norm.const_mul (x ^ (-c))).mono' (kernel_continuous m c x hc hx).aestronglyMeasurable
  filter_upwards [] with t
  exact le_of_eq (norm_kernel m c x t hx)

/-- Mellin inversion expressed as a real integral over the line. -/
theorem mellinInv_eq_integral (m : ℕ) (c x : ℝ) :
    mellinInv c (fun s : ℂ => s⁻¹ ^ (m + 1)) x =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, kernel m c x t := by
  unfold mellinInv kernel
  simp only [Complex.real_smul, smul_eq_mul]

#print axioms kernel_integrable
#print axioms mellinInv_eq_integral
end GPY.VerticalKernel
