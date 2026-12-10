import Submission.CertChecked
import Submission.ApproxRoot

/-! # A real root of the certified 56-variable system

The center and approximate inverse have different dyadic denominators. We keep these
explicit when converting the integer certificates for `I - KJ` and `K F` to real bounds.
-/

namespace E97Cert
noncomputable section

open Matrix

local notation "D" => ((2 : ℝ)^96)
local notation "P" => ((2 : ℝ)^120)

private def realMat (M : Fin 56 → Fin 56 → ℤ) : Matrix (Fin 56) (Fin 56) ℝ :=
  fun i j => (M i j : ℝ)

private def center (i : Fin 56) : ℝ := (C i : ℝ) / D

private def precond : Matrix (Fin 56) (Fin 56) ℝ := fun i j => (U i j : ℝ) / P

private theorem rowCenter (M : Fin 56 → Fin 56 → ℤ) (i : Fin 56) :
    (realMat M *ᵥ center) i = ((∑ j, M i j * C j : ℤ) : ℝ) / D := by
  simp only [Matrix.mulVec, dotProduct, realMat, center, ← mul_div_assoc, ← Finset.sum_div,
    Int.cast_sum, Int.cast_mul]

private theorem rowH (i : Fin 56) : (realMat H *ᵥ center) i = (HC i : ℝ) / D :=
  rowCenter H i

private theorem rowL (i : Fin 56) : (realMat L *ᵥ center) i = (LC i : ℝ) / D :=
  rowCenter L i

private theorem realJac (i j : Fin 56) :
    ApproxRoot.jac (realMat H) (realMat L) center i j = (IJ i j : ℝ) / D := by
  have h : (IJ i j : ℝ) = 2 * (HC i : ℝ) * (H i j : ℝ) + 6 * (LC i : ℝ) * (L i j : ℝ) := by
    exact_mod_cast hIntJ i j
  rw [ApproxRoot.jac, rowH, rowL, h]
  simp only [realMat]
  ring

private theorem realRes (i : Fin 56) :
    ApproxRoot.residual (realMat H) (realMat L) center i = (IF i : ℝ) / D^2 := by
  have h : (IF i : ℝ) = (HC i : ℝ)^2 + 3 * (LC i : ℝ)^2 - 4 * D^2 := by
    exact_mod_cast hIntF i
  rw [ApproxRoot.residual, rowH, rowL, h]
  ring

private theorem precondBound (i : Fin 56) : ∑ j, |precond i j| ≤ (2 : ℝ)^37 := by
  simp only [precond, abs_div, abs_of_pos (by positivity : 0 < P), ← Finset.sum_div]
  apply (div_le_iff₀ (by positivity)).2
  exact_mod_cast hIntK i

private theorem errorEntry (i j : Fin 56) :
    (1 - precond * ApproxRoot.jac (realMat H) (realMat L) center) i j =
      ((if i = j then P*D else 0) - ∑ k, (U i k : ℝ) * (IJ k j : ℝ)) / (P*D) := by
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
  simp only [precond, realJac, div_mul_div_comm, ← Finset.sum_div]
  split_ifs <;> ring

private theorem errorBound (i : Fin 56) :
    ∑ j, |(1 - precond * ApproxRoot.jac (realMat H) (realMat L) center) i j| ≤ 1/4 := by
  have h : 4 * (∑ j, |(if i = j then P*D else 0) - ∑ k, (U i k : ℝ) * (IJ k j : ℝ)|) ≤ P*D := by
    exact_mod_cast hIntErr i
  simp only [errorEntry, abs_div, abs_of_pos (by positivity : 0 < P*D), ← Finset.sum_div]
  apply (div_le_iff₀ (by positivity)).2
  exact (show ∀ a b : ℝ, 4*a ≤ b → a ≤ 1/4*b by intros; linarith) _ _ h

private theorem residualBound (i : Fin 56) :
    |(precond *ᵥ ApproxRoot.residual (realMat H) (realMat L) center) i| ≤ (1/2^70)/2 := by
  have h : |∑ j, (U i j : ℝ) * (IF j : ℝ)| * 2^71 ≤ P*D^2 := by exact_mod_cast hIntRes i
  simp only [Matrix.mulVec, dotProduct, precond, realRes, div_mul_div_comm, ← Finset.sum_div,
    abs_div, abs_of_pos (by positivity : 0 < P*D^2)]
  apply (div_le_iff₀ (by positivity)).2
  linarith only [h]

/-- An exact solution in the radius-`2⁻⁷⁰` coordinate box around the dyadic center. -/
theorem root168 : ∃ t : Fin 56 → ℝ,
    (∀ i, |t i - (C i : ℝ)/(2 : ℝ)^96| ≤ (2 : ℝ)^(-70 : ℤ)) ∧
    ∀ i, (∑ j, (H i j : ℝ)*t j)^2 + 3*(∑ j, (L i j : ℝ)*t j)^2 = 4 := by
  rw [show (2 : ℝ)^(-70 : ℤ) = 1/2^70 by norm_num]
  apply ApproxRoot.square_root (realMat H) (realMat L) precond center (1/2^70) (2^37) (1/4) 6 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _
    precondBound errorBound residualBound (by norm_num)
  · intro i
    change ∑ j, |(H i j : ℝ)| ≤ 6
    exact_mod_cast hIntH i
  · intro i
    change ∑ j, |(L i j : ℝ)| ≤ 6
    exact_mod_cast hIntL i

end
end E97Cert
