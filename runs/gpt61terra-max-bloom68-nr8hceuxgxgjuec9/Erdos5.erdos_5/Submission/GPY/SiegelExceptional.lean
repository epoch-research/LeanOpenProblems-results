import Submission.GPY.SiegelInducedCharacters
import Submission.GPY.SiegelPowerCompare

/-!
# The exceptional-real-zero branch

Fix one primitive quadratic character with a real zero close to one.  The
four-factor positive residue inequality, induction to a common level, and
uniform small-power upper bounds for the other factors yield a power-law lower
bound for all primitive quadratic `L(1)` values.  The fixed exceptional
conductor is handled by an individual finite minimum.
-/

open Complex Real Filter Finset Set MeasureTheory
open scoped ComplexOrder Topology BigOperators
set_option maxHeartbeats 20000000
namespace GPY.SiegelExceptional
open GPY.SiegelInducedCharacters GPY.SiegelPowerCompare GPY.SiegelNoZero
open GPY.SiegelPositiveResidue GPY.SiegelResidueApplications GPY.SiegelLValueUpper
open GPY.VaughanReduction

/-- A fixed real zero produces an arbitrary-power lower bound for all
primitive quadratic characters of a different conductor. -/
theorem exceptional_distinct_lower {a : ℕ} [NeZero a] (ha : 2 ≤ a)
    (χ₀ : DirichletCharacter ℂ a) (hχ₀prim : χ₀.IsPrimitive) (hχ₀sq : χ₀ ^ 2 = 1)
    (β ε : ℝ) (hβlo : 7 / 8 < β) (hβhi : β < 1)
    (hzero : χ₀.LFunction (β : ℂ) = 0) (hε : 0 < ε)
    (hclose : 64 * (1 - β) ≤ ε / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (b : ℕ) [NeZero b], 2 ≤ b → a ≠ b →
      ∀ ψ : DirichletCharacter ℂ b, ψ.IsPrimitive → ψ ^ 2 = 1 →
        c / (b : ℝ) ^ ε ≤ ‖ψ.LFunction 1‖ := by
  let r : ℝ := 64 * (1 - β)
  let d : ℝ := ε / 4
  let A : ℝ := (weightFloor / 2) * (1 - β)
  let U : ℝ := valueUpperConstant d
  let B : ℝ := (2 : ℝ) ^ a.primeFactors.card
  let C : ℝ := (scaleConstant * (a : ℝ)) ^ r * U ^ (2 : ℕ) * (a : ℝ) ^ (2 * d) * B
  let c : ℝ := A / C
  have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hK : 0 < scaleConstant := by have := scaleConstant_ge_two; linarith
  have hd : 0 < d := by dsimp [d]; linarith
  have hU : 0 < U := valueUpperConstant_pos d hd
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos (by have := weightFloor_pos; linarith) (by linarith)
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := div_pos hA hC
  refine ⟨c, hc, ?_⟩
  intro b hb0 hb hab ψ hψprim hψsq
  letI : NeZero (a * b) := ⟨Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  let χ := liftLeft (b := b) χ₀
  let ψ' := liftRight (a := a) ψ
  have hχne₀ : χ₀ ≠ 1 := primitive_ne_one χ₀ hχ₀prim (by omega)
  have hψne₀ : ψ ≠ 1 := primitive_ne_one ψ hψprim (by omega)
  have hχne : χ ≠ 1 := liftLeft_ne_one χ₀ hχne₀
  have hψne : ψ' ≠ 1 := liftRight_ne_one ψ hψne₀
  have hχsq : χ ^ 2 = 1 := liftLeft_sq χ₀ hχ₀sq
  have hψsq' : ψ' ^ 2 = 1 := liftRight_sq ψ hψsq
  have hprodne : χ * ψ' ≠ 1 := lift_product_ne_one χ₀ ψ hχ₀prim hψprim hψsq hab
  have hzero' : χ.LFunction (β : ℂ) = 0 := liftLeft_preserves_zero χ₀ hχne₀ _ hzero
  have hres := three_character_lower_of_real_zero χ ψ' hχsq hψsq' hχne hψne hprodne
    β hβlo hβhi hzero'
  have hupperχ : ‖χ.LFunction 1‖ ≤ U * ((a * b : ℕ) : ℝ) ^ d :=
    norm_LFunction_one_le_rpow (a * b) χ hχne d hd
  have hupperprod : ‖(χ * ψ').LFunction 1‖ ≤ U * ((a * b : ℕ) : ℝ) ^ d :=
    norm_LFunction_one_le_rpow (a * b) (χ * ψ') hprodne d hd
  have hupperψ : ‖ψ'.LFunction 1‖ ≤ B * ‖ψ.LFunction 1‖ :=
    norm_liftRight_one_le ψ hψne₀
  have hmajor : 0 ≤ U * ((a * b : ℕ) : ℝ) ^ d :=
    mul_nonneg hU.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hψmajor : 0 ≤ B * ‖ψ.LFunction 1‖ := mul_nonneg hB.le (norm_nonneg _)
  have hupper : ‖χ.LFunction 1‖ * ‖ψ'.LFunction 1‖ * ‖(χ * ψ').LFunction 1‖ ≤
      (U * ((a * b : ℕ) : ℝ) ^ d) ^ (2 : ℕ) * (B * ‖ψ.LFunction 1‖) := by
    calc
      _ ≤ (U * ((a * b : ℕ) : ℝ) ^ d) * (B * ‖ψ.LFunction 1‖) *
          (U * ((a * b : ℕ) : ℝ) ^ d) :=
        mul_le_mul (mul_le_mul hupperχ hupperψ (norm_nonneg _) hmajor)
          hupperprod (norm_nonneg _) (mul_nonneg hmajor hψmajor)
      _ = _ := by ring
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hexp : r + 2 * d ≤ ε := by dsimp [r, d]; linarith
  have hbase : A / (scaleConstant * ((a : ℝ) * (b : ℝ))) ^ r ≤
      (U * ((a : ℝ) * (b : ℝ)) ^ d) ^ (2 : ℕ) * (B * ‖ψ.LFunction 1‖) := by
    have h := hres.trans hupper
    simpa only [Nat.cast_mul] using h
  have h := amplified_power_lower A scaleConstant (a : ℝ) (b : ℝ) U B r d ε
    ‖ψ.LFunction 1‖ hA hK haR hbR hU hB (norm_nonneg _) hexp hbase
  exact h

/-- A fixed exceptional zero yields the lower bound for *all* primitive
quadratic characters; the exceptional conductor itself is a finite case. -/
theorem uniform_lower_of_real_zero {a : ℕ} [NeZero a] (ha : 2 ≤ a)
    (χ₀ : DirichletCharacter ℂ a) (hχ₀prim : χ₀.IsPrimitive) (hχ₀sq : χ₀ ^ 2 = 1)
    (β ε : ℝ) (hβlo : 7 / 8 < β) (hβhi : β < 1)
    (hzero : χ₀.LFunction (β : ℂ) = 0) (hε : 0 < ε)
    (hclose : 64 * (1 - β) ≤ ε / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (b : ℕ) [NeZero b], 2 ≤ b →
      ∀ ψ : DirichletCharacter ℂ b, ψ.IsPrimitive → ψ ^ 2 = 1 →
        c / (b : ℝ) ^ ε ≤ ‖ψ.LFunction 1‖ := by
  obtain ⟨c₁, hc₁, hdistinct⟩ := exceptional_distinct_lower ha χ₀ hχ₀prim hχ₀sq
    β ε hβlo hβhi hzero hε hclose
  obtain ⟨c₀, hc₀, hfixed⟩ := fixed_level_positive a (by omega)
  refine ⟨min c₀ c₁, lt_min hc₀ hc₁, ?_⟩
  intro b hb0 hb ψ hψprim hψsq
  by_cases hab : a = b
  · subst b
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hpow : 1 ≤ (a : ℝ) ^ ε := Real.one_le_rpow ha1 hε.le
    calc
      _ ≤ min c₀ c₁ := div_le_self (lt_min hc₀ hc₁).le hpow
      _ ≤ c₀ := min_le_left _ _
      _ ≤ ‖ψ.LFunction 1‖ := hfixed ψ hψprim
  · have hpow : 0 ≤ (b : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact (div_le_div_of_nonneg_right (min_le_right _ _) hpow).trans
      (hdistinct b hb hab ψ hψprim hψsq)

#print axioms exceptional_distinct_lower
#print axioms uniform_lower_of_real_zero
end GPY.SiegelExceptional
