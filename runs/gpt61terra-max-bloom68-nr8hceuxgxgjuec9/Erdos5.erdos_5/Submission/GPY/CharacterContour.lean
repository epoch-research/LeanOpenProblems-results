import Submission.GPY.ContourShift

/-!
# Character sums from a finite zero-free rectangle

A nonprincipal Dirichlet L-function is entire.  On any zero-free closed
rectangle its logarithmic derivative is holomorphic.  Combining this fact,
Cauchy--Goursat, and the uniform Perron error yields an explicit character-sum
bound in terms of the rectangle height, width, and a logarithmic-derivative
supremum.  The zero-free rectangle and the supremum are hypotheses; this file
does not prove a quantitative zero-free region or Siegel--Walfisz.
-/

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology ArithmeticFunction
set_option maxHeartbeats 8000000
namespace GPY.CharacterContour
open GPY.ArithmeticPerron GPY.PerronKernel GPY.PerronHalf GPY.CharacterPerron
open GPY.ContourShift GPY.PrimePowersCharacters GPY.ScaleBounds

/-- The negative logarithmic derivative of a Dirichlet L-function. -/
noncomputable def negLogDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s

/-- Its holomorphy on a closed set follows from nonvanishing and the
entireness of a nonprincipal Dirichlet L-function. -/
theorem differentiableOn_negLogDeriv {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (S : Set ℂ)
    (hzero : ∀ s ∈ S, DirichletCharacter.LFunction χ s ≠ 0) :
    DifferentiableOn ℂ (negLogDeriv χ) S := by
  have hL := DirichletCharacter.differentiable_LFunction hχ
  unfold negLogDeriv
  exact hL.deriv.differentiableOn.neg.div hL.differentiableOn hzero

/-- The normalizing factor in a parameterized Perron integral has norm at
most one. -/
theorem norm_perron_normalizer_le_one :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  apply (inv_le_one₀ (by positivity : 0 < 2 * Real.pi)).2
  have := Real.pi_gt_three
  linarith

/-- A nonprincipal character sum is bounded by the three contour edges and
an explicit uniform Perron truncation error.  The constant `K` is absolute. -/
theorem exists_character_sum_bound_of_rectangle :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (N : ℕ) (b H M : ℝ), 1 ≤ N → 0 < b →
      b ≤ 1 + (logScale (N + 1))⁻¹ → 0 < H → 0 ≤ M →
      (∀ s ∈ contourRectangle b (1 + (logScale (N + 1))⁻¹) H,
        DirichletCharacter.LFunction χ s ≠ 0) →
      (∀ s ∈ contourRectangle b (1 + (logScale (N + 1))⁻¹) H,
        ‖negLogDeriv χ s‖ ≤ M) →
      ‖psiCharacterSum q N χ‖ ≤
        (M * (halfCutoff N) ^ b / b) * (2 * H) +
        2 * ((M * (halfCutoff N) ^ (1 + (logScale (N + 1))⁻¹) / H) *
          (1 + (logScale (N + 1))⁻¹ - b)) +
        K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 / H := by
  obtain ⟨K, hK, hPerron⟩ := exists_uniform_character_perron
  refine ⟨K, hK, ?_⟩
  intro q hq χ hχ N b H M hN hb hbc hH hM hzero hbound
  let c := 1 + (logScale (N + 1))⁻¹
  let P : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    (∫ t : ℝ in (-H)..H,
      negLogDeriv χ (verticalLine c t) * perronIntegrand (halfCutoff N) c t)
  have hx : 1 ≤ halfCutoff N := by
    have hnr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [halfCutoff]
    linarith
  have hG := differentiableOn_negLogDeriv χ hχ (contourRectangle b c H) hzero
  have he := norm_verticalIntegral_le_of_rectangle (negLogDeriv χ) (halfCutoff N)
    b c H M hx hb hbc hH hM hG hbound
  have hnorm : ‖P‖ ≤ (M * (halfCutoff N) ^ b / b) * (2 * H) +
      2 * ((M * (halfCutoff N) ^ c / H) * (c - b)) := by
    dsimp [P]
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖∫ t : ℝ in (-H)..H,
          negLogDeriv χ (verticalLine c t) * perronIntegrand (halfCutoff N) c t‖ :=
        mul_le_mul_of_nonneg_right norm_perron_normalizer_le_one (norm_nonneg _)
      _ ≤ _ := by simpa using he
  have herr := hPerron q χ N H hH
  change ‖P - psiCharacterSum q N χ‖ ≤
    K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 / H at herr
  calc
    _ = ‖P - (P - psiCharacterSum q N χ)‖ := by congr 1; ring
    _ ≤ ‖P‖ + ‖P - psiCharacterSum q N χ‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hnorm herr

#print axioms differentiableOn_negLogDeriv
#print axioms norm_perron_normalizer_le_one
#print axioms exists_character_sum_bound_of_rectangle
end GPY.CharacterContour
