import FormalConjecturesUtil

/-! A bounded additive perturbation of a dilated lattice. -/
namespace Erdos1Aux
open Finset Matrix
open scoped Matrix

/-- Additive stability of the minimum in the maximum norm. -/
theorem noSmallStable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]
    (T : Matrix I J ℚ) (L : Matrix J I ℚ) (E : Matrix I J ℚ) (hL : L * T = 1)
    (hadm : ∀ z : J → ℤ, (∀ i, |(T *ᵥ (fun j ↦ (z j : ℚ))) i| < 1) → z = 0) :
    ∃ c : ℚ, 0 < c ∧ ∀ b B : ℚ, B + c ≤ b → 0 < B → ∀ z : J → ℤ,
       (∀ i, |((b • T + E) *ᵥ (fun j ↦ (z j : ℚ))) i| < B) → z = 0 := by
  classical
  let P := E * L
  let K : ℚ := ∑ i, ∑ j, |P i j|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K+1, by linarith, ?_⟩
  intro b B hb hB z hz
  let v : J → ℚ := fun j ↦ z j
  let x := T *ᵥ v
  obtain ⟨p, -, hmax'⟩ := univ.exists_max_image (fun i => |x i|) univ_nonempty
  have hmax (i) : |x i| ≤ |x p| := hmax' i (mem_univ _)
  apply hadm
  suffices |x p| < 1 from fun i => lt_of_le_of_lt (hmax i) this
  by_contra! h1
  have heq : (P *ᵥ x) = E *ᵥ v := by
    dsimp only [P, x]; rw [mulVec_mulVec, Matrix.mul_assoc, hL, Matrix.mul_one]
  have hE : |(E *ᵥ v) p| ≤ K * |x p| := by
    rw [← heq]
    calc
      |(P *ᵥ x) p| ≤ ∑ i, |P p i * x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |P p i| * |x p| := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hmax i) (abs_nonneg _)
      _ = (∑ i, |P p i|) * |x p| := (sum_mul ..).symm
      _ ≤ K * |x p| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact single_le_sum (s := univ) (f := fun i : I => ∑ j, |P i j|)
          (fun i _ => sum_nonneg fun j _ => abs_nonneg _) (mem_univ p)
  have hd := abs_sub (b * x p + (E *ᵥ v) p) ((E *ᵥ v) p)
  rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (by linarith : 0 ≤ b)] at hd
  have hz' : |b*x p + (E *ᵥ v) p| < B := by
    simpa only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, v] using hz p
  nlinarith [mul_nonneg (show 0 ≤ b-(B+K+1) by linarith) (abs_nonneg (x p)),
    mul_nonneg hB.le (show 0 ≤ |x p| - 1 by linarith)]
end Erdos1Aux
