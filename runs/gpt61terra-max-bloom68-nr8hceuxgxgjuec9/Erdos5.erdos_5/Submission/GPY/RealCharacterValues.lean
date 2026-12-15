import Submission.GPY.FourCharacterLSeries
import Submission.GPY.CharacterBlockIdentity

/-!
# Real values and positivity at one for quadratic characters

The complete-period series shows that a quadratic nonprincipal character's
L-function is real on the positive real axis.  Positivity of the coefficients
of `ζ(s)L(s,χ)`, followed by continuity and Mathlib's qualitative
nonvanishing, gives strict positivity at `s = 1`.  No uniform lower bound is
asserted.
-/

open Complex Real Filter Set Finset ArithmeticFunction
open scoped ComplexOrder Topology BigOperators
set_option maxHeartbeats 8000000
namespace GPY.RealCharacterValues
open GPY.CharacterBlocks GPY.CharacterBlockSeries GPY.CharacterBlockIdentity
open GPY.FourCharacterLSeries

/-- Every value of a quadratic complex Dirichlet character is real. -/
theorem quadratic_character_im_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) (a : ZMod q) : (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h | h | h <;> simp [h]

/-- A real power of a natural-number base, regarded as a complex power, is
real. -/
theorem nat_cpow_real_im_zero (n : ℕ) (x : ℝ) :
    (((n : ℕ) : ℂ) ^ (x : ℂ)).im = 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n) x]
  simp

/-- Every finite complete block is real at a real argument. -/
theorem characterBlock_im_zero {q : ℕ} (M k : ℕ) (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) (x : ℝ) : (characterBlock q M k χ (x : ℂ)).im = 0 := by
  unfold characterBlock
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Complex.mul_im, quadratic_character_im_zero χ hχ]
  have h := nat_cpow_real_im_zero (M + k * q + 1 + j) (-x)
  simp only [Complex.ofReal_neg] at h
  rw [h]
  ring

/-- A quadratic nonprincipal Dirichlet L-function is real at every positive
real argument. -/
theorem LFunction_im_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (hχne : χ ≠ 1)
    (x : ℝ) (hx : 0 < x) : (χ.LFunction (x : ℂ)).im = 0 := by
  have hx' : 0 < ((x : ℂ)).re := by simpa using hx
  rw [LFunction_eq_partial_add_blocks 0 χ hχne (x : ℂ) hx']
  simp only [characterPartial, Finset.range_zero, Finset.sum_empty, zero_add]
  unfold characterBlockSeries
  rw [Complex.im_tsum (summable_characterBlock 0 χ hχne (x : ℂ) hx')]
  simp [characterBlock_im_zero _ _ χ hχ x]

/-- For a quadratic character, `ζ(s)L(s,χ)` is positive on the real line
to the right of one. -/
theorem zeta_mul_LFunction_pos_of_one_lt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) {x : ℝ} (hx : 1 < x) :
    0 < riemannZeta (x : ℂ) * χ.LFunction (x : ℂ) := by
  have habs : LSeries.abscissaOfAbsConv χ.zetaMul ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun y hy =>
      χ.LSeriesSummable_zetaMul (by simpa using hy))
  have hxE : (1 : EReal) < x := by exact_mod_cast hx
  have hp := LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one) (habs.trans_lt hxE)
  rw [LSeries_zetaMul χ (by simpa using hx)] at hp
  exact hp

/-- The real part is strictly positive for every real `x > 1`. -/
theorem LFunction_re_pos_of_one_lt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) {x : ℝ} (hx : 1 < x) :
    0 < (χ.LFunction (x : ℂ)).re := by
  have hp := (Complex.pos_iff.mp (zeta_mul_LFunction_pos_of_one_lt χ hχ hx)).1
  have hzpos := riemannZeta_re_pos_of_one_lt hx
  have hzim := riemannZeta_im_eq_zero_of_one_lt hx
  rw [Complex.mul_re, hzim, zero_mul, sub_zero] at hp
  exact (mul_pos_iff_of_pos_left hzpos).mp hp

/-- A nonprincipal quadratic L-function is strictly positive at one.  The
constant is individual to the character; no uniform lower bound is obtained. -/
theorem LFunction_re_pos_at_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (hχne : χ ≠ 1) :
    0 < (χ.LFunction 1).re := by
  let F : ℝ → ℝ := fun x => (χ.LFunction (x : ℂ)).re
  have hF : Continuous F :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχne).continuous.comp
      Complex.continuous_ofReal)
  have hnonneg : 0 ≤ F 1 := by
    have htend : Tendsto F (𝓝[>] (1 : ℝ)) (𝓝 (F 1)) :=
      (hF.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto htend
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (LFunction_re_pos_of_one_lt χ hχ hx).le
  have him : (χ.LFunction 1).im = 0 := by
    simpa using LFunction_im_zero χ hχ hχne 1 (by norm_num)
  have hne : χ.LFunction 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχne
  have hre : (χ.LFunction 1).re ≠ 0 := by
    intro h
    apply hne
    apply Complex.ext
    · simpa using h
    · simpa using him
  change 0 ≤ (χ.LFunction 1).re at hnonneg
  exact lt_of_le_of_ne hnonneg (Ne.symm hre)

/-- If no real zero lies between a positive `β` and one, the L-function is
positive at `β`. -/
theorem LFunction_re_pos_of_no_real_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (hχne : χ ≠ 1)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hzero : ∀ t ∈ Set.Icc β 1, χ.LFunction (t : ℂ) ≠ 0) :
    0 < (χ.LFunction (β : ℂ)).re := by
  let F : ℝ → ℝ := fun x => (χ.LFunction (x : ℂ)).re
  have hF : Continuous F :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχne).continuous.comp
      Complex.continuous_ofReal)
  have hF1 : 0 < F 1 := by simpa [F] using LFunction_re_pos_at_one χ hχ hχne
  by_contra hbad
  have hFβ : F β ≤ 0 := le_of_not_gt hbad
  have hmem : (0 : ℝ) ∈ Set.Icc (F β) (F 1) := ⟨hFβ, hF1.le⟩
  obtain ⟨t, ht, htzero⟩ := intermediate_value_Icc hβ1 hF.continuousOn hmem
  have htpos : 0 < t := hβ.trans_le ht.1
  have him := LFunction_im_zero χ hχ hχne t htpos
  apply hzero t ht
  apply Complex.ext
  · simpa [F] using htzero
  · simpa using him

#print axioms quadratic_character_im_zero
#print axioms LFunction_im_zero
#print axioms zeta_mul_LFunction_pos_of_one_lt
#print axioms LFunction_re_pos_at_one
#print axioms LFunction_re_pos_of_no_real_zero
end GPY.RealCharacterValues
