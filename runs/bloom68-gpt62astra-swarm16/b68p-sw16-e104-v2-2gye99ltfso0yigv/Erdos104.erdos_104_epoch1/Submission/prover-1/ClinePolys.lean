import Submission.ClineTypes
set_option autoImplicit false
namespace Erdos104.ClineFold
noncomputable section
open Polynomial
open scoped ComplexConjugate
def splitPoly : Cline → ℂ[X][X]
  | .line n d => X - C (C (lineM n) * X + C (lineB n d))
  | .circle o R => C (X - C o) * (X - C (C (conj o))) - C (C ((R : ℂ)^2))
private theorem line_normal_ne_zero {n : ℂ} {d : ℝ} (hg : Good (.line n d)) : n ≠ 0 := by
  have hn := hg.1
  rintro rfl
  simp at hn
theorem on_iff_splitPoly_eval_eq_zero {g : Cline} (hg : Good g) (z : ℂ) :
    On g z ↔ (splitPoly g).eval₂ (evalRingHom z) (conj z) = 0 := by
  cases g with
  | line n d =>
    have hn := line_normal_ne_zero hg
    have hunit : n * conj n = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hg.1]
    have hc : conj n = n⁻¹ := by
      rw [← mul_right_inj' hn, hunit, mul_inv_cancel₀ hn]
    have he : n * (conj z - (lineM n * z + lineB n d)) =
        ((2 * (z * conj n).re - 2*d : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, ← Complex.add_conj, map_mul, Complex.conj_conj, hc]
      simp only [lineM, lineB, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hn]
      ring
    calc On (.line n d) z ↔ ((2 * (z * conj n).re - 2*d : ℝ) : ℂ) = 0 := by
           rw [Complex.ofReal_eq_zero]
           change _ = _ ↔ _
           constructor <;> intro h <;> linarith
         _ ↔ _ := by rw [← he, mul_eq_zero_iff_left hn]; simp [splitPoly]
  | circle o R =>
    change ‖z - o‖ = R ↔ _
    simp only [splitPoly, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, coe_evalRingHom, eval_sub,
      eval_X, eval_C]
    rw [← map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, sub_eq_zero, ← Complex.ofReal_pow,
      Complex.ofReal_inj, sq_eq_sq₀ (norm_nonneg _) (show 0 < R from hg).le]
theorem on_iff_splitPoly_aeval_eq_zero {g : Cline} (hg : Good g) (z : ℂ) :
    On g z ↔ (splitPoly g).eval₂ (aeval z).toRingHom (conj z) = 0 := by
  have he : (aeval z : ℂ[X] →ₐ[ℂ] ℂ).toRingHom = evalRingHom z := by ext <;> simp
  rw [he]
  exact on_iff_splitPoly_eval_eq_zero hg z
theorem splitPoly_contact_iff (g : Cline) {K : Type*} [Field K] [Algebra ℂ K]
    (q r h : K) (hh : h ≠ 0) :
    (splitPoly g).eval₂ (aeval (q+h)).toRingHom (r+h⁻¹) = 0 ↔
      let u := coeff g q r
      u.1*h^2 + u.2.1*h + u.2.2 = 0 := by
  let s := match g with
    | .line .. => -h
    | .circle .. => h
  have hs : s ≠ 0 := by cases g <;> simpa [s] using hh
  have he : s * (splitPoly g).eval₂ (aeval (q+h)).toRingHom (r+h⁻¹) =
      (coeff g q r).1*h^2 + (coeff g q r).2.1*h + (coeff g q r).2.2 := by
    cases g <;> simp [s, splitPoly, coeff, eval₂_mul, eval₂_pow] <;> field_simp [hh] <;> ring
  rw [← mul_eq_zero_iff_left hs, he]
open Filter Complex in
theorem eventually_scalarGood {ι : Type*} [Finite ι] (gs : ι → Cline) :
    ∀ᶠ t : ℝ in cofinite, ∀ i, ScalarGood ((1-I*t)/2) ((1+I*t)/2) (gs i) := by
  apply eventually_all.mpr
  intro i
  cases gs i with
  | line n d =>
    let m := lineM n
    let bad := {t : ℝ | (1-I*t)/2 + (1+I*t)/2 * m = 0}
    have hs : bad.Subsingleton := by
      intro x hx y hy
      change (1-I*x)/2 + (1+I*x)/2 * m = 0 at hx
      change (1-I*y)/2 + (1+I*y)/2 * m = 0 at hy
      by_cases hm : m = 1
      · rw [hm] at hx
        ring_nf at hx
        exact (one_ne_zero hx).elim
      have he : ((x : ℂ) - y) * (I * (m-1)) = 0 := by linear_combination 2*hx - 2*hy
      exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero_iff_right
        (mul_ne_zero I_ne_zero (sub_ne_zero.mpr hm))).mp he))
    exact hs.finite.eventually_cofinite_notMem
  | circle o R =>
    filter_upwards with t
    constructor <;> apply div_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0) <;>
      intro he <;> simpa using congrArg Complex.re he
end
end Erdos104.ClineFold
