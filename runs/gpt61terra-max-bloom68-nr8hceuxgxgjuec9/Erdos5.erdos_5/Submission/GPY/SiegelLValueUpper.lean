import Submission.GPY.CharacterLVerticalBound

/-!
# Uniform upper bounds for `L(1,χ)`

The complete-block approximation with cutoff `2q²` gives a logarithmic
upper bound for every nonprincipal character.  In particular, the bound is
`O_δ(q^δ)` for every positive `δ`.
-/

open Complex Real Filter Finset Set
open scoped Topology BigOperators
set_option maxHeartbeats 12000000
namespace GPY.SiegelLValueUpper
open GPY.CharacterLVerticalBound GPY.ScaleBounds

/-- A uniform logarithmic bound for nonprincipal L-functions at one. -/
theorem norm_LFunction_one_le_log (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ 4 * Real.exp 1 * (3 + 2 * Real.log (q : ℝ)) := by
  let M : ℕ := 2 * q ^ 2
  have hqN : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hqN
  have hqp : (0 : ℝ) < q := by linarith
  have hq2 : 1 ≤ (q : ℝ) ^ 2 := by nlinarith
  have hM : 1 ≤ M := by dsimp [M]; nlinarith
  have hL : 0 < logScale (M + 1) := by have := logScale_ge_one (M + 1); linarith
  have hslo : 1 - 1 / (2 * logScale (M + 1)) ≤ (1 : ℂ).re := by
    simp only [Complex.one_re]
    have h : 0 ≤ 1 / (2 * logScale (M + 1)) := by positivity
    linarith
  have hcut : (q : ℝ) ^ 2 * (2 + |(1 : ℂ).im|) ≤ (M : ℝ) := by
    dsimp [M]
    simp only [Complex.one_im, abs_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    ring_nf
    exact le_rfl
  have hbound := norm_LFunction_le_logScale χ hχ M hM 1 hslo (by norm_num) hcut
  have hMpos : 0 < (((M + 1 : ℕ)) : ℝ) := by exact_mod_cast Nat.succ_pos M
  have hMq : (((M + 1 : ℕ)) : ℝ) ≤ 3 * (q : ℝ) ^ 2 := by
    dsimp [M]
    push_cast
    linarith
  have hlog := Real.log_le_log hMpos hMq
  have hthree := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : (q : ℝ) ^ 2 ≠ 0),
    Real.log_pow] at hlog
  have hscale : logScale (M + 1) ≤ 3 + 2 * Real.log (q : ℝ) := by
    dsimp [logScale]
    push_cast at hlog ⊢
    norm_num at hthree hlog ⊢
    linarith
  exact hbound.trans (mul_le_mul_of_nonneg_left hscale (by positivity))

/-- A convenient positive constant for the arbitrary small-power bound. -/
noncomputable def valueUpperConstant (δ : ℝ) : ℝ :=
  4 * Real.exp 1 * (3 + 2 / δ)

theorem valueUpperConstant_pos (δ : ℝ) (hδ : 0 < δ) : 0 < valueUpperConstant δ := by
  unfold valueUpperConstant
  positivity

/-- Every nonprincipal `L(1,χ)` is `O_δ(q^δ)` uniformly in its level. -/
theorem norm_LFunction_one_le_rpow (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (δ : ℝ) (hδ : 0 < δ) :
    ‖χ.LFunction 1‖ ≤ valueUpperConstant δ * (q : ℝ) ^ δ := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hpow : 1 ≤ (q : ℝ) ^ δ := Real.one_le_rpow hq hδ.le
  have hlog := Real.log_le_rpow_div (show (0 : ℝ) ≤ q by linarith) hδ
  have hreal : 3 + 2 * Real.log (q : ℝ) ≤ (3 + 2 / δ) * (q : ℝ) ^ δ := by
    have hdiv : 2 * ((q : ℝ) ^ δ / δ) = (2 / δ) * (q : ℝ) ^ δ := by ring
    nlinarith [hdiv]
  have h := norm_LFunction_one_le_log q χ hχ
  calc
    _ ≤ 4 * Real.exp 1 * (3 + 2 * Real.log (q : ℝ)) := h
    _ ≤ 4 * Real.exp 1 * ((3 + 2 / δ) * (q : ℝ) ^ δ) :=
      mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = _ := by dsimp [valueUpperConstant]; ring

#print axioms norm_LFunction_one_le_log
#print axioms valueUpperConstant_pos
#print axioms norm_LFunction_one_le_rpow
end GPY.SiegelLValueUpper
