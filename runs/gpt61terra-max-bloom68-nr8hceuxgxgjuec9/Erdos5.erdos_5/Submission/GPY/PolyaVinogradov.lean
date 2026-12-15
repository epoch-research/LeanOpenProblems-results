import Submission.GPY.FiniteStepFourier
import Submission.GPY.ShiftedCharacterLargeSieve

/-!
# An elementary Pólya–Vinogradov bound for primitive characters

Primitive Gauss inversion and the geometric-sum estimates give an explicit
square-root-modulus bound for a character sum over any shifted interval.
The result is unconditional and does not use PNT, Siegel–Walfisz, or BV.
The constant is deliberately nonoptimal.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 1500000

namespace GPY.PolyaVinogradov

open GPY.ExponentialKernel GPY.CharacterLargeSieve GPY.FiniteStepFourier
open GPY.GaussNorm GPY.PrimitiveCharacter

/-- A shifted additive character sum differs from the unshifted exponential
sum by a phase of norm one. -/
theorem norm_shifted_additiveSum {q : ℕ} [NeZero q] (N M : ℕ) (r : ZMod q) :
    ‖∑ n ∈ Finset.range N, ZMod.stdAddChar (r * ((M + n : ℕ) : ZMod q))‖ =
      ‖exponentialSum N ((r.val : ℝ) / q)‖ := by
  have heq : (∑ n ∈ Finset.range N, ZMod.stdAddChar (r * ((M + n : ℕ) : ZMod q))) =
      phase (((r.val : ℝ) / q) * M) * exponentialSum N ((r.val : ℝ) / q) := by
    unfold exponentialSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [stdAddChar_mul_eq_phase]
    have h : (r.val : ℝ) / q * ((M + n : ℕ) : ℝ) =
        (r.val : ℝ) / q * M + (r.val : ℝ) / q * n := by push_cast; ring
    rw [h, phase_add]
  rw [heq, norm_mul, phase_norm, one_mul]

/-- Exact Gauss-transform identity for a shifted character sum. -/
theorem shifted_sum_gauss_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (N M : ℕ) :
    tau χ⁻¹ * (∑ n ∈ Finset.range N, χ ((M + n : ℕ) : ZMod q)) =
      ∑ r : ZMod q, χ⁻¹ r *
        (∑ n ∈ Finset.range N, ZMod.stdAddChar (r * ((M + n : ℕ) : ZMod q))) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [primitive_gauss_at χ hχ]
  ring

/-- Primitive characters of modulus greater than one vanish at the zero
residue, including their inverses. -/
theorem char_zero_of_one_lt {q : ℕ} (χ : DirichletCharacter ℂ q) (hq : 1 < q) :
    χ (0 : ZMod q) = 0 := by
  apply MulChar.map_nonunit
  intro hu
  have hcop : Nat.Coprime 0 q := (ZMod.isUnit_iff_coprime 0 q).1 (by simpa using hu)
  have heq : q = 1 := (Nat.coprime_zero_left q).1 hcop
  omega

/-- An explicit Pólya–Vinogradov inequality for every shifted interval and
every primitive character of modulus greater than one. -/
theorem primitive_character_interval_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 1 < q) (N M : ℕ) :
    ‖∑ n ∈ Finset.range N, χ ((M + n : ℕ) : ZMod q)‖ ≤
      Real.sqrt (q : ℝ) * (1 + 2 * (1 + Real.log (q : ℝ))) := by
  classical
  let W : ℝ := 1 + 2 * (1 + Real.log (q : ℝ))
  let S : ℂ := ∑ n ∈ Finset.range N, χ ((M + n : ℕ) : ZMod q)
  let E : ZMod q → ℂ := fun r =>
    ∑ n ∈ Finset.range N, ZMod.stdAddChar (r * ((M + n : ℕ) : ZMod q))
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsqrt : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqpos
  have hτ : ‖tau χ⁻¹‖ = Real.sqrt (q : ℝ) := by
    have hsq := norm_tau_sq χ⁻¹ (primitive_inv χ hχ)
    calc
      _ = Real.sqrt (‖tau χ⁻¹‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = _ := by rw [hsq]
  have hpoint (r : ZMod q) : ‖χ⁻¹ r * E r‖ ≤ (q : ℝ) * stepCoeffWeight r := by
    by_cases hr : r = 0
    · subst r
      rw [char_zero_of_one_lt χ⁻¹ hq, zero_mul, norm_zero]
      exact mul_nonneg hqpos.le (stepCoeffWeight_nonneg _)
    · have hc : ‖χ⁻¹ r‖ ≤ 1 := χ⁻¹.norm_le_one r
      have he : ‖E r‖ = ‖exponentialSum N ((r.val : ℝ) / q)‖ :=
        norm_shifted_additiveSum N M r
      have hnormalized := normalized_exponentialSum_le_weight N r hr
      have hmul := mul_le_mul_of_nonneg_left hnormalized hqpos.le
      have hcancel : (q : ℝ) * ((q : ℝ)⁻¹ *
          ‖exponentialSum N ((r.val : ℝ) / q)‖) =
          ‖exponentialSum N ((r.val : ℝ) / q)‖ := by field_simp
      rw [hcancel] at hmul
      rw [norm_mul, he]
      calc
        _ ≤ 1 * ‖exponentialSum N ((r.val : ℝ) / q)‖ :=
          mul_le_mul_of_nonneg_right hc (norm_nonneg _)
        _ ≤ (q : ℝ) * stepCoeffWeight r := by simpa using hmul
  have hsum : ‖tau χ⁻¹ * S‖ ≤ (q : ℝ) * W := by
    rw [show tau χ⁻¹ * S = ∑ r : ZMod q, χ⁻¹ r * E r from
      shifted_sum_gauss_identity χ hχ N M]
    calc
      _ ≤ ∑ r : ZMod q, ‖χ⁻¹ r * E r‖ := norm_sum_le _ _
      _ ≤ ∑ r : ZMod q, (q : ℝ) * stepCoeffWeight r := Finset.sum_le_sum (fun r hr => hpoint r)
      _ = (q : ℝ) * ∑ r : ZMod q, stepCoeffWeight r := by rw [Finset.mul_sum]
      _ ≤ (q : ℝ) * W := mul_le_mul_of_nonneg_left sum_stepCoeffWeight_le hqpos.le
  rw [norm_mul, hτ] at hsum
  have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hqpos.le
  have hsum' : Real.sqrt (q : ℝ) * ‖S‖ ≤
      Real.sqrt (q : ℝ) * (Real.sqrt (q : ℝ) * W) := by
    calc
      _ ≤ (q : ℝ) * W := hsum
      _ = (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) * W :=
        congrArg (fun x : ℝ => x * W) hsq.symm
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ hsqrt).mp hsum'

#print axioms norm_shifted_additiveSum
#print axioms shifted_sum_gauss_identity
#print axioms char_zero_of_one_lt
#print axioms primitive_character_interval_le

end GPY.PolyaVinogradov
