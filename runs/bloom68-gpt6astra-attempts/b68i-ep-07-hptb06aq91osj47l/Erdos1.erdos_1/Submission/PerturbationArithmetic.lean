import Submission.FlowDefs

/-!
# Arithmetic separation of a fixed affine perturbation

An integer adjugate bounds the error relative to the original matrix.  Thus a
fixed integral offset suffices for every dyadic scale, with no operator-norm
or uniform-in-dimension assumptions.
-/

namespace ErdosFlow

open Matrix
open scoped BigOperators

/-- A row-sum bound for an integer matrix acting on a coordinatewise bounded vector. -/
theorem abs_mulVec_le_row_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (y : Fin n → ℤ) (M : ℤ) (hy : ∀ j, |y j| ≤ M) (i : Fin m) :
    |(A.mulVec y) i| ≤ (∑ j, |A i j|) * M := by
  calc
    |(A.mulVec y) i| = |∑ j, A i j * y j| := rfl
    _ ≤ ∑ j, |A i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |A i j| * |y j| := by simp only [abs_mul]
    _ ≤ ∑ j, |A i j| * M := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * M := by rw [Finset.sum_mul]

/-- The total absolute-entry sum of `F adj(B)` controls `Fz` by any bound on
all coordinates of `Cz`, when the lower determinant is a positive integer. -/
theorem exists_integer_perturbation_bound {n : ℕ}
    (C F : Matrix (Fin (n + 1)) (Fin n) ℤ)
    (hdet : 0 < (lowerBlock C).det) :
    ∃ L : ℤ, 0 ≤ L ∧ ∀ (z : Fin n → ℤ) (M : ℤ),
      0 ≤ M → (∀ i, |(C.mulVec z) i| ≤ M) →
      ∀ i, |(F.mulVec z) i| ≤ L * M := by
  let B := lowerBlock C
  let D := F * B.adjugate
  let L : ℤ := ∑ i, ∑ j, |D i j|
  have hL : 0 ≤ L := by
    apply Finset.sum_nonneg
    intro i _
    exact Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨L, hL, fun z M hM hz i => ?_⟩
  have hBz : ∀ j, |(B.mulVec z) j| ≤ M := fun j => hz j.succ
  have heq : D.mulVec (B.mulVec z) = B.det • F.mulVec z := by
    dsimp [D]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.adjugate_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
  have hD := abs_mulVec_le_row_sum D (B.mulVec z) M hBz i
  have hrow : (∑ j, |D i j|) ≤ L := by
    change (∑ j, |D i j|) ≤ ∑ k, ∑ j, |D k j|
    exact Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg (D k j)) (Finset.mem_univ i)
  have hh : B.det * |(F.mulVec z) i| ≤ L * M := by
    calc
      B.det * |(F.mulVec z) i| = |(D.mulVec (B.mulVec z)) i| := by
        rw [heq]
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (show 0 < B.det from hdet)]
      _ ≤ (∑ j, |D i j|) * M := hD
      _ ≤ L * M := mul_le_mul_of_nonneg_right hrow hM
  have hdet1 : 1 ≤ B.det := hdet
  calc
    |(F.mulVec z) i| ≤ B.det * |(F.mulVec z) i| := by
      simpa using mul_le_mul_of_nonneg_right hdet1 (abs_nonneg ((F.mulVec z) i))
    _ ≤ L * M := hh

/-- There is one integral offset such that every dyadic affine perturbation is
separated at the desired scale.  The radix length is exactly `k + 1`. -/
theorem exists_separating_perturbation_offset {n : ℕ}
    (C F : Matrix (Fin (n + 1)) (Fin n) ℤ)
    (hsep : Separated C) (hdet : 0 < (lowerBlock C).det) :
    ∃ L : ℤ, 0 ≤ L ∧ ∀ (k : ℕ) (z : Fin n → ℤ),
      (∀ i, |((perturb C F ((2 : ℤ) ^ k + L)).mulVec z) i| < (2 : ℤ) ^ (k + 1)) →
      z = 0 := by
  obtain ⟨L, hL, hbound⟩ := exists_integer_perturbation_bound C F hdet
  refine ⟨L, hL, fun k z hz => ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin (n + 1) => |(C.mulVec z) i|) Finset.univ_nonempty
  have hmax : ∀ j, |(C.mulVec z) j| ≤ |(C.mulVec z) i| := fun j => hi j (Finset.mem_univ j)
  have hF := hbound z |(C.mulVec z) i| (abs_nonneg _) hmax i
  have hp : 0 < (2 : ℤ) ^ k := pow_pos (by norm_num) _
  have ht : 0 ≤ (2 : ℤ) ^ k + L := by omega
  have htriangle :
      ((2 : ℤ) ^ k + L) * |(C.mulVec z) i| ≤
        |((perturb C F ((2 : ℤ) ^ k + L)).mulVec z) i| + |(F.mulVec z) i| := by
    have heq : ((2 : ℤ) ^ k + L) * (C.mulVec z) i =
        ((perturb C F ((2 : ℤ) ^ k + L)).mulVec z) i - (F.mulVec z) i := by
      simp [perturb, Matrix.add_mulVec, Matrix.smul_mulVec]
    calc
      ((2 : ℤ) ^ k + L) * |(C.mulVec z) i| =
          |((2 : ℤ) ^ k + L) * (C.mulVec z) i| := by
        rw [abs_mul, abs_of_nonneg ht]
      _ = |((perturb C F ((2 : ℤ) ^ k + L)).mulVec z) i - (F.mulVec z) i| := by rw [heq]
      _ ≤ _ := abs_sub _ _
  have hi2 : |(C.mulVec z) i| < 2 := by
    have hh := hz i
    rw [pow_succ] at hh
    nlinarith
  exact hsep z fun j => lt_of_le_of_lt (hmax j) hi2

end ErdosFlow
