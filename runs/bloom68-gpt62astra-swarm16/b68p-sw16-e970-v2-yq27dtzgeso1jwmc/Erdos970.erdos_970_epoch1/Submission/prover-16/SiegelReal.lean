import Submission.SiegelDisk
import Submission.SiegelPositive

/-!
# Real values and the sign dichotomy for the Landau–Siegel products

We use `χ ^ 2 = 1` for the quadratic-character hypothesis. The Abel integral
shows that a nonprincipal such character has real `L`-values on the positive
real axis. At `1` the value is positive, by the Dirichlet coefficients of
`ζ L`, continuity from the right, and nonvanishing.

`exceptional_zero_or_uniform_nonpos` combines this positivity with the negative
sign of `ζ` immediately to the left of its pole. In the zero-free case the
same real point works for every character at every positive level.
-/

namespace SiegelReal

open Filter Set MeasureTheory
open scoped Topology ComplexOrder

section Character

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The continued L-function of a nonprincipal quadratic character is real on
`(0, ∞)`, including the part where the Euler product is unavailable. -/
theorem LFunction_im_eq_zero (hχ : χ ≠ 1) (hχ₂ : χ ^ 2 = 1) {x : ℝ} (hx : 0 < x) :
    (χ.LFunction x).im = 0 := by
  have hA (n : ℕ) : (SiegelDisk.charSum χ n).im = 0 := by
    simp [SiegelDisk.charSum, Complex.im_sum, (SiegelPositive.sq_eq_one_iff_im_eq_zero χ).mp hχ₂]
  rw [SiegelDisk.LFunction_eq_charSum_integral hχ (s := x) hx, Complex.im_ofReal_mul]
  apply mul_eq_zero_of_right
  rw [← RCLike.im_eq_complex_im,
    ← integral_im (SiegelDisk.integrableOn_charSum_mul_cpow hχ (s := x) hx zero_lt_one)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  have ht₀ : 0 ≤ t := (zero_lt_one.trans ht).le
  rw [show -((x : ℂ) + 1) = ((-(x + 1) : ℝ) : ℂ) by simp,
    ← Complex.ofReal_cpow ht₀]
  simp only [RCLike.im_eq_complex_im, Complex.im_mul_ofReal, hA, zero_mul]

/-- The cast form of realness, for use in identities of complex functions. -/
theorem LFunction_eq_ofReal_re (hχ : χ ≠ 1) (hχ₂ : χ ^ 2 = 1) {x : ℝ} (hx : 0 < x) :
    χ.LFunction x = ((χ.LFunction x).re : ℂ) :=
  Complex.ext rfl (LFunction_im_eq_zero hχ hχ₂ hx)

/-- To the right of `1`, `ζ(x)L(χ,x) ≥ 1` and `ζ(x) > 0`, so the real part
of `L(χ,x)` is positive. This step allows the principal character as well. -/
theorem LFunction_re_pos_of_one_lt (hχ₂ : χ ^ 2 = 1) {x : ℝ} (hx : 1 < x) :
    0 < (χ.LFunction x).re := by
  have h := Complex.re_le_re (SiegelPositive.one_le_of_hasSum
    (DirichletCharacter.zetaMul_nonneg hχ₂) χ.isMultiplicative_zetaMul.map_one
    (SiegelPositive.twoProduct_hasSum χ (s := x) hx))
  simp only [SiegelPositive.twoProduct, Complex.one_re, Complex.mul_re,
    riemannZeta_im_eq_zero_of_one_lt hx, zero_mul, sub_zero] at h
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h) (riemannZeta_re_pos_of_one_lt hx).le

private lemma continuous_LFunction_re (hχ : χ ≠ 1) :
    Continuous (fun x : ℝ ↦ (χ.LFunction x).re) :=
  Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
    Complex.continuous_ofReal)

/-- Continuity gives nonnegativity at `1`; realness and nonvanishing give strict positivity. -/
theorem LFunction_one_re_pos (hχ : χ ≠ 1) (hχ₂ : χ ^ 2 = 1) : 0 < (χ.LFunction 1).re := by
  have h₀ : 0 ≤ (χ.LFunction 1).re := ge_of_tendsto
    ((continuous_LFunction_re hχ).continuousWithinAt (s := Ioi 1) (x := 1))
    (eventually_nhdsWithin_of_forall fun _ hx ↦ (LFunction_re_pos_of_one_lt hχ₂ hx).le)
  refine h₀.lt_of_ne fun h ↦ DirichletCharacter.LFunction_apply_one_ne_zero hχ ?_
  exact Complex.ext h.symm (LFunction_im_eq_zero hχ hχ₂ (x := 1) zero_lt_one)

/-- Strict positivity as a complex-order statement, i.e. a positive *real* number. -/
theorem LFunction_one_pos (hχ : χ ≠ 1) (hχ₂ : χ ^ 2 = 1) : 0 < χ.LFunction 1 :=
  Complex.pos_iff.mpr ⟨LFunction_one_re_pos hχ hχ₂,
    (LFunction_im_eq_zero hχ hχ₂ (x := 1) zero_lt_one).symm⟩

/-- In a complex residue formula one may take the real residue factor to be the norm. -/
theorem LFunction_one_eq_norm (hχ : χ ≠ 1) (hχ₂ : χ ^ 2 = 1) :
    χ.LFunction 1 = (‖χ.LFunction 1‖ : ℂ) := by
  rw [← Complex.re_eq_norm.mpr (LFunction_one_pos hχ hχ₂).le]
  exact LFunction_eq_ofReal_re hχ hχ₂ (x := 1) zero_lt_one

/-- A nonpositive real value below `1` forces a zero before `1`. The left endpoint
is included: the starting value itself may already be zero. -/
theorem exists_zero_of_LFunction_re_nonpos (hχ : χ ≠ 1) (hχ₂ : χ ^ 2 = 1) {x : ℝ}
    (hx : x ∈ Ioo 0 1) (hL : (χ.LFunction x).re ≤ 0) :
    ∃ β ∈ Ico x 1, χ.LFunction β = 0 := by
  obtain ⟨β, hβ, hzero⟩ := intermediate_value_Ico hx.2.le (continuous_LFunction_re hχ).continuousOn
    (show 0 ∈ Ico ((χ.LFunction x).re) ((χ.LFunction 1).re) from ⟨hL, LFunction_one_re_pos hχ hχ₂⟩)
  exact ⟨β, hβ, Complex.ext hzero (LFunction_im_eq_zero hχ hχ₂ (hx.1.trans_le hβ.1))⟩

end Character

/-- Conjugation symmetry makes the zeta function real on the entire real axis. -/
theorem riemannZeta_im_eq_zero (x : ℝ) : (riemannZeta x).im = 0 :=
  Complex.conj_eq_iff_im.mp (by rw [← riemannZeta_conj, Complex.conj_ofReal])

/-- The residue `1` implies that `ζ(x)` is strictly negative real for all real `x`
sufficiently close to `1` on the left. -/
theorem eventually_riemannZeta_neg : ∀ᶠ x : ℝ in 𝓝[<] 1, riemannZeta x < 0 := by
  have hcast : Tendsto Complex.ofReal (𝓝[<] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hx ↦ Complex.ofReal_ne_one.mpr (mem_Iio.mp hx).ne)
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp (riemannZeta_residue_one.comp hcast)
  have hpos : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < (x - 1) * (riemannZeta x).re := by
    simpa [Function.comp_def, Complex.mul_re] using
      hlim.eventually_const_lt (show 0 < (1 : ℂ).re by simp)
  filter_upwards [hpos, eventually_mem_nhdsWithin] with x hx hx₁
  exact Complex.neg_iff.mpr ⟨neg_of_mul_pos_right hx (sub_nonpos.mpr (mem_Iio.mp hx₁).le),
    riemannZeta_im_eq_zero x⟩

/-- A negative real zeta value can be chosen past any prescribed left endpoint below `1`. -/
theorem exists_riemannZeta_neg {a : ℝ} (ha : a < 1) :
    ∃ β ∈ Ioo a 1, riemannZeta β < 0 :=
  ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ha)).and eventually_riemannZeta_neg).exists

/-- **Uniform sign dichotomy.** The first branch supplies one fixed level, character and
zero. In the second branch the evaluation point is chosen *before* the level and
character: no common modulus or uniform modulus of continuity is needed. -/
theorem exceptional_zero_or_uniform_nonpos {η : ℝ} (hη : 0 < η) :
    (∃ (r : ℕ) (_ : NeZero r) (ψ : DirichletCharacter ℂ r), ψ ≠ 1 ∧ ψ ^ 2 = 1 ∧
      ∃ β ∈ Ioo (max (9 / 10) (1 - η)) 1, ψ.LFunction β = 0) ∨
    (∃ β ∈ Ioo (max (9 / 10) (1 - η)) 1, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ ^ 2 = 1 → (riemannZeta β * χ.LFunction β).re ≤ 0) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro hno
  obtain ⟨β, hβ, hζ⟩ := exists_riemannZeta_neg (max_lt (by norm_num : (9 / 10 : ℝ) < 1)
    (sub_lt_self 1 hη))
  have hβ₀ : 0 < β := (by norm_num : (0 : ℝ) < 9 / 10).trans
    ((le_max_left _ _).trans_lt hβ.1)
  refine ⟨β, hβ, ?_⟩
  intro q _ χ hχ hχ₂
  have hL : 0 < (χ.LFunction β).re := by
    by_contra! hn
    obtain ⟨γ, hγ, hzero⟩ := exists_zero_of_LFunction_re_nonpos hχ hχ₂ ⟨hβ₀, hβ.2⟩ hn
    exact hno ⟨q, inferInstance, χ, hχ, hχ₂, γ, ⟨hβ.1.trans_le hγ.1, hγ.2⟩, hzero⟩
  obtain ⟨hζre, hζim⟩ := Complex.neg_iff.mp hζ
  rw [Complex.mul_re, hζim, zero_mul, sub_zero]
  exact (mul_neg_of_neg_of_pos hζre hL).le

end SiegelReal
