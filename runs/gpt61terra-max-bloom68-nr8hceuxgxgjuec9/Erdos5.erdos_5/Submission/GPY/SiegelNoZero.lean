import Submission.GPY.SiegelResidueApplications
import Submission.GPY.VaughanReduction
import Submission.GPY.PrimitiveCharacter

/-!
# The zero-free branch of the real-character value estimate

If no primitive quadratic character has a real zero in a fixed short interval
below one, the one-character smoothed residue inequality implies a uniform
arbitrary-power lower bound.  The same file records a positive minimum for
any fixed conductor, using only individual nonvanishing and finiteness.
-/

open Complex Real Filter Finset Set MeasureTheory
open scoped ComplexOrder Topology BigOperators
set_option maxHeartbeats 15000000
namespace GPY.SiegelNoZero
open GPY.SiegelResidueApplications GPY.SiegelPositiveResidue GPY.VaughanReduction
open GPY.PrimitiveCharacter

/-- On any fixed level greater than one, all primitive character values at
one have a common positive lower bound. -/
theorem fixed_level_positive (q : ℕ) [NeZero q] (hq : 1 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → c ≤ ‖χ.LFunction 1‖ := by
  classical
  let S := primitiveSet q
  by_cases hS : S.Nonempty
  · obtain ⟨χ₀, hχ₀, hmin⟩ := Finset.exists_min_image S (fun χ => ‖χ.LFunction 1‖) hS
    have hprim : χ₀.IsPrimitive := (mem_primitiveSet χ₀).mp hχ₀
    have hne := primitive_ne_one χ₀ hprim hq
    have hc : 0 < ‖χ₀.LFunction 1‖ := norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hne)
    refine ⟨‖χ₀.LFunction 1‖, hc, ?_⟩
    intro χ hχ
    exact hmin χ ((mem_primitiveSet χ).mpr hχ)
  · refine ⟨1, by norm_num, ?_⟩
    intro χ hχ
    exact (hS ⟨χ, (mem_primitiveSet χ).mpr hχ⟩).elim

/-- The one-character residue estimate with an arbitrary larger conductor
exponent. -/
theorem one_character_power_lower {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχsq : χ ^ 2 = 1) (hχne : χ ≠ 1)
    (β ε : ℝ) (hβlo : 7 / 8 < β) (hβhi : β < 1)
    (heps : 64 * (1 - β) ≤ ε)
    (hzero : ∀ t ∈ Set.Icc β 1, χ.LFunction (t : ℂ) ≠ 0) :
    ((weightFloor / 2) * (1 - β) / scaleConstant ^ (64 * (1 - β))) /
      (q : ℝ) ^ ε ≤ ‖χ.LFunction 1‖ := by
  let r : ℝ := 64 * (1 - β)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hqp : (0 : ℝ) < q := by linarith
  have hK : 0 < scaleConstant := by have := scaleConstant_ge_two; linarith
  have hKpow : 0 < scaleConstant ^ r := Real.rpow_pos_of_pos hK _
  have hqpow : 0 < (q : ℝ) ^ r := Real.rpow_pos_of_pos hqp _
  have hqbound : (q : ℝ) ^ r ≤ (q : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hq heps
  have hden : (scaleConstant * (q : ℝ)) ^ r ≤ scaleConstant ^ r * (q : ℝ) ^ ε := by
    rw [Real.mul_rpow hK.le hqp.le]
    exact mul_le_mul_of_nonneg_left hqbound hKpow.le
  have hnum : 0 ≤ (weightFloor / 2) * (1 - β) := by
    exact mul_nonneg (by have := weightFloor_pos; linarith) (by linarith)
  have hdenpos : 0 < (scaleConstant * (q : ℝ)) ^ r := Real.rpow_pos_of_pos (mul_pos hK hqp) _
  have hbase := one_character_lower_of_no_real_zero χ hχsq hχne β hβlo hβhi hzero
  calc
    _ = ((weightFloor / 2) * (1 - β)) / (scaleConstant ^ r * (q : ℝ) ^ ε) := by ring
    _ ≤ ((weightFloor / 2) * (1 - β)) / (scaleConstant * (q : ℝ)) ^ r :=
      div_le_div_of_nonneg_left hnum hdenpos hden
    _ ≤ ‖χ.LFunction 1‖ := hbase

/-- Uniform Siegel-type bound in the branch with no real zero in the chosen
interval. -/
theorem uniform_lower_of_no_real_zero (β ε : ℝ)
    (hβlo : 7 / 8 < β) (hβhi : β < 1) (heps : 64 * (1 - β) ≤ ε)
    (hzero : ∀ (q : ℕ) [NeZero q], 2 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ^ 2 = 1 →
        ∀ t ∈ Set.Icc β 1, χ.LFunction (t : ℂ) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 2 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ^ 2 = 1 →
        c / (q : ℝ) ^ ε ≤ ‖χ.LFunction 1‖ := by
  let c : ℝ := (weightFloor / 2) * (1 - β) / scaleConstant ^ (64 * (1 - β))
  have hK : 0 < scaleConstant := by have := scaleConstant_ge_two; linarith
  have hc : 0 < c := by dsimp [c]; exact div_pos (mul_pos (by have := weightFloor_pos; linarith) (by linarith)) (Real.rpow_pos_of_pos hK _)
  refine ⟨c, hc, ?_⟩
  intro q hq0 hq χ hprim hsq
  exact one_character_power_lower χ hsq (primitive_ne_one χ hprim (by omega)) β ε hβlo hβhi heps
    (hzero q hq χ hprim hsq)

#print axioms fixed_level_positive
#print axioms one_character_power_lower
#print axioms uniform_lower_of_no_real_zero
end GPY.SiegelNoZero
