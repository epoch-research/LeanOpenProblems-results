import Submission.KernelDefs

/-!
# The three-point inequality for the logarithmic sum kernel

The elementary estimates `(x - √(a*b))² ≥ 0` and
`(a+b - 2*√(a*b))² ≥ 0` imply the logarithmic three-point inequality.
Consequently the quadratic form of `log (v i + v j)` is nonpositive on
`e_i - (e_a + e_b)/2`. No integral representation or full conditional negative
definiteness theorem is needed.

The midpoint-vector helpers live in their own namespace and do not depend on
`Submission.KernelBound`.
-/

open scoped BigOperators

namespace Erdos126Kernel

/-- The real three-point inequality for the logarithmic sum kernel. -/
theorem log_three_point_nonpos (x a b : ℝ)
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) :
    Real.log (2 * x) + Real.log (2 * a) / 4 + Real.log (2 * b) / 4 +
      Real.log (a + b) / 2 - Real.log (x + a) - Real.log (x + b) ≤ 0 := by
  let r : ℝ := Real.sqrt (a * b)
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos ha hb)
  have hrsq : r ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  have hy : 0 < a + b := add_pos ha hb
  have hyr : 0 < a + b + 2 * r := by positivity
  have hfirst : x * (a + b + 2 * r) ≤ (x + a) * (x + b) := by
    nlinarith only [sq_nonneg (x - r), hrsq]
  have hsecond : 8 * r * (a + b) ≤ (a + b + 2 * r) ^ 2 := by
    nlinarith only [sq_nonneg (a + b - 2 * r)]
  have hlog_first := Real.log_le_log (mul_pos hx hyr) hfirst
  rw [Real.log_mul hx.ne' hyr.ne',
    Real.log_mul (add_pos hx ha).ne' (add_pos hx hb).ne'] at hlog_first
  have hlog_second := Real.log_le_log (by positivity : 0 < 8 * r * (a + b)) hsecond
  rw [Real.log_mul (by positivity : 8 * r ≠ 0) hy.ne',
    Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hr.ne', Real.log_pow] at hlog_second
  have hlog_r : Real.log r = (Real.log a + Real.log b) / 2 := by
    dsimp [r]
    rw [Real.log_sqrt (mul_pos ha hb).le, Real.log_mul ha.ne' hb.ne']
  have hlog_eight : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    calc
      Real.log (8 : ℝ) = Real.log ((2 : ℝ) ^ 3) := by norm_num
      _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
  rw [hlog_r, hlog_eight] at hlog_second
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha.ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hb.ne']
  norm_num only [Nat.cast_ofNat] at hlog_second
  linarith only [hlog_first, hlog_second]

namespace LogKernel

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The vector `e_i - (e_a + e_b)/2`, with no distinctness requirements. -/
def midpointVector (i a b : ι) : ι → ℝ := by
  classical
  exact fun k => (if k = i then 1 else 0) -
    ((if k = a then 1 else 0) + (if k = b then 1 else 0)) / 2

/-- Evaluation of a finite linear form on the midpoint vector. -/
theorem sum_midpointVector_mul (i a b : ι) (f : ι → ℝ) :
    (∑ k, midpointVector i a b k * f k) = f i - (f a + f b) / 2 := by
  classical
  simp [midpointVector, sub_mul, add_mul, div_mul_eq_mul_div,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ite_mul]

/-- A symmetric kernel's quadratic form on the midpoint vector. This also
holds when any of the three indices coincide. -/
theorem quad_midpointVector (Q : ι → ι → ℝ)
    (hsymm : ∀ j k, Q j k = Q k j) (i a b : ι) :
    quad Q (midpointVector i a b) =
      Q i i + Q a a / 4 + Q b b / 4 + Q a b / 2 - Q i a - Q i b := by
  have hexpand : quad Q (midpointVector i a b) =
      ∑ j, midpointVector i a b j * (∑ k, midpointVector i a b k * Q j k) := by
    unfold quad
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hexpand]
  simp_rw [sum_midpointVector_mul]
  rw [hsymm a i, hsymm b i, hsymm b a]
  ring

/-- The logarithmic sum kernel is nonpositive on every three-point midpoint
vector. Only positivity of the underlying real numbers is required. -/
theorem quad_log_midpoint_nonpos (v : ι → ℝ) (hv : ∀ j, 0 < v j)
    (i a b : ι) :
    quad (fun j k => Real.log (v j + v k)) (midpointVector i a b) ≤ 0 := by
  rw [quad_midpointVector _ (fun j k => by rw [add_comm (v j) (v k)])]
  simpa only [← two_mul] using
    log_three_point_nonpos (v i) (v a) (v b) (hv i) (hv a) (hv b)

/-- The natural-number version, with the sum cast to `ℝ` inside the logarithm. -/
theorem quad_log_midpoint_nonpos_nat (v : ι → ℕ) (hv : ∀ j, 0 < v j)
    (i a b : ι) :
    quad (fun j k => Real.log ((v j + v k : ℕ) : ℝ)) (midpointVector i a b) ≤ 0 := by
  simpa only [Nat.cast_add] using
    quad_log_midpoint_nonpos (fun j => (v j : ℝ))
      (fun j => by exact_mod_cast hv j) i a b

/-- Subtracting a positive semidefinite remainder from the logarithmic sum
kernel preserves its midpoint inequality. Symmetry is needed only for `C`;
symmetry of `P` need not be assumed separately. -/
theorem midpoint_le_of_log_add_psd (v : ι → ℝ) (hv : ∀ j, 0 < v j)
    (C P : ι → ι → ℝ) (hsymm : ∀ j k, C j k = C k j)
    (hdiag : ∀ j, C j j = 0) (hpsd : ∀ z, 0 ≤ quad P z)
    (hdecomp : ∀ j k, Real.log (v j + v k) = C j k + P j k)
    (i a b : ι) : C a b ≤ 2 * (C i a + C i b) := by
  have hlog := quad_log_midpoint_nonpos v hv i a b
  have hsplit : quad (fun j k => Real.log (v j + v k)) (midpointVector i a b) =
      quad C (midpointVector i a b) + quad P (midpointVector i a b) := by
    simp only [quad, hdecomp, mul_add, add_mul, Finset.sum_add_distrib]
  rw [hsplit] at hlog
  have hc : quad C (midpointVector i a b) ≤ 0 := by
    linarith only [hlog, hpsd (midpointVector i a b)]
  rw [quad_midpointVector C hsymm, hdiag i, hdiag a, hdiag b] at hc
  linarith only [hc]

/-- Natural-number version of the PSD-remainder transfer. -/
theorem midpoint_le_of_log_add_psd_nat (v : ι → ℕ) (hv : ∀ j, 0 < v j)
    (C P : ι → ι → ℝ) (hsymm : ∀ j k, C j k = C k j)
    (hdiag : ∀ j, C j j = 0) (hpsd : ∀ z, 0 ≤ quad P z)
    (hdecomp : ∀ j k, Real.log ((v j + v k : ℕ) : ℝ) = C j k + P j k)
    (i a b : ι) : C a b ≤ 2 * (C i a + C i b) := by
  apply midpoint_le_of_log_add_psd (fun j => (v j : ℝ))
    (fun j => by exact_mod_cast hv j) C P hsymm hdiag hpsd _ i a b
  intro j k
  simpa only [Nat.cast_add] using hdecomp j k

end
end LogKernel
end Erdos126Kernel
