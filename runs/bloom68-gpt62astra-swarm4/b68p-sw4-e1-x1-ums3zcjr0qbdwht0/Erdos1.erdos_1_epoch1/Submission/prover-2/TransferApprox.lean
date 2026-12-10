import FormalConjecturesUtil
import Submission.TransferSNF

/-! # Unimodular approximation of rational matrices with zero column sums -/

namespace Erdos1.Transfer

open Filter
open scoped Topology

variable {d : ℕ}

/-- Lift the columns of `U` to the zero-sum hyperplane and append the last basis vector. -/
private def completion (U : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of fun i k => Fin.lastCases (if i = Fin.last d then 1 else 0)
    (fun j => Fin.lastCases (-(∑ a, U a j)) (fun a => U a j) i) k

private theorem det_completion (U : Matrix (Fin d) (Fin d) ℤ) : (completion U).det = U.det := by
  have htop : (completion U).submatrix Fin.castSucc Fin.castSucc = U := by
    ext i j
    simp [completion]
  have hlast (i : Fin (d + 1)) : completion U i (Fin.last d) = if i = Fin.last d then 1 else 0 := by
    simp [completion]
  rw [Matrix.det_succ_column _ (Fin.last d), Fin.sum_univ_castSucc]
  simp [hlast, Fin.castSucc_ne_last, htop, ← two_mul, pow_mul]

/-- The identity with `L` on its first superdiagonal. -/
private def shear (L : Fin d → ℤ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  1 + Matrix.of fun i k => Fin.cases 0 (fun j => if i = j.castSucc then L j else 0) k

private theorem det_shear (L : Fin d → ℤ) : (shear L).det = 1 := by
  have htri : (shear L).IsUpperTriangular := by
    intro i k h
    change k < i at h
    simp only [shear, Matrix.add_apply, Matrix.one_apply_ne h.ne', Matrix.of_apply, zero_add]
    induction k using Fin.cases with
    | zero => rfl
    | succ j => simp [(j.castSucc_lt_succ.trans h).ne']
  have hdiag (k : Fin (d + 1)) : shear L k k = 1 := by
    induction k using Fin.cases with
    | zero => simp [shear]
    | succ j => simp [shear, j.castSucc_lt_succ.ne']
  simp [Matrix.det_of_isUpperTriangular htri, hdiag]

private theorem mul_shear_succ (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (L : Fin d → ℤ)
    (i : Fin (d + 1)) (j : Fin d) :
    (G * shear L) i j.succ = G i j.succ + G i j.castSucc * L j := by
  rw [shear, Matrix.mul_add, Matrix.mul_one]
  simp [Matrix.mul_apply, mul_ite]

private theorem tendsto_inv_two_pow : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))

private theorem tendsto_dyadic_floor (a : ℝ) :
    Tendsto (fun n : ℕ => (⌊a * (2 : ℝ) ^ n⌋ : ℝ) / 2 ^ n) atTop (𝓝 a) := by
  have hlo : Tendsto (fun n : ℕ => a - ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 a) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub tendsto_inv_two_pow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro n
    have hp : 0 < (2 : ℝ) ^ n := by positivity
    rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
    exact (Int.sub_one_lt_floor _).le
  · intro n
    exact (div_le_iff₀ (by positivity)).2 (Int.floor_le _)

private theorem tendsto_dyadic_column (u v : ℤ) (a : ℝ) :
    Tendsto (fun n : ℕ => ((u + v * ⌊a * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) / 2 ^ n)
      atTop (𝓝 ((v : ℝ) * a)) := by
  have hu : Tendsto (fun n : ℕ => (u : ℝ) / 2 ^ n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_two_pow.const_mul (u : ℝ)
  simpa only [Int.cast_add, Int.cast_mul, add_div, mul_div_assoc, zero_add] using
    hu.add ((tendsto_dyadic_floor a).const_mul (v : ℝ))

/-- After an integral unimodular change of source basis, `ρ • T` is an entrywise limit of the
last `d` columns of unimodular integer matrices divided by `2 ^ n`. -/
theorem primitive_approx (T : Matrix (Fin (d + 1)) (Fin d) ℚ) (hzero : ∀ j, ∑ i, T i j = 0)
    (hdet : (T.submatrix Fin.castSucc id).det ≠ 0) (ρ : ℝ) :
    ∃ (V : Matrix (Fin d) (Fin d) ℤ) (M : ℕ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ),
      IsUnit V.det ∧ (∀ n, IsUnit (M n).det) ∧
        ∀ i j, Tendsto (fun n : ℕ => (M n i j.succ : ℝ) / 2 ^ n) atTop
          (𝓝 (ρ * ((T * V.map (fun x : ℤ => (x : ℚ))) i j : ℝ))) := by
  classical
  obtain ⟨U, V, s, hU, hV, _, hsmith⟩ := SNF.projected_smith _ hdet
  let Vq := V.map (fun x : ℤ => (x : ℚ))
  have htop (i j : Fin d) : (T * Vq) i.castSucc j = (U i j : ℚ) * s j := by
    change ((T.submatrix Fin.castSucc id) * Vq) i j = _
    rw [hsmith, Matrix.mul_diagonal, Matrix.map_apply]
  have hsum (j : Fin d) : ∑ i, (T * Vq) i j = 0 := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hzero]
  -- Both sides agree on the top chart; zero column sums determine the remaining row.
  have hcol (i : Fin (d + 1)) (j : Fin d) : (T * Vq) i j = (completion U i j.castSucc : ℚ) * s j := by
    refine Fin.lastCases ?_ (fun a => ?_) i
    · have hj := hsum j
      rw [Fin.sum_univ_castSucc] at hj
      simp only [htop] at hj
      simpa [completion, Finset.sum_mul] using eq_neg_of_add_eq_zero_right hj
    · simpa [completion] using htop a j
  let L (n : ℕ) (j : Fin d) : ℤ := ⌊(ρ * (s j : ℝ)) * 2 ^ n⌋
  refine ⟨V, fun n => completion U * shear (L n), hV, ?_, ?_⟩
  · intro n
    simpa only [Matrix.det_mul, det_completion, det_shear, mul_one] using hU
  · intro i j
    change Tendsto _ _ (𝓝 (ρ * ((T * Vq) i j : ℝ)))
    rw [hcol, Rat.cast_mul, Rat.cast_intCast, mul_left_comm ρ]
    simpa only [mul_shear_succ, L] using
      tendsto_dyadic_column (completion U i j.succ) (completion U i j.castSucc) (ρ * (s j : ℝ))

end Erdos1.Transfer
