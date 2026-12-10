import FormalConjecturesUtil
import Submission.Radix

/-! # Transferring an admissible approximation to an integer box -/
namespace Erdos1.Transfer

open Matrix Filter
open scoped Topology
variable {d : ℕ}

private theorem minor_abs (T : Matrix (Fin (d+1)) (Fin d) ℝ) (hzero : ∀ j, ∑ i, T i j = 0)
    (i : Fin (d+1)) : |(T.submatrix i.succAbove id).det| = |(T.submatrix Fin.castSucc id).det| := by
  have hz : ∑ i, T i = 0 := by ext j; simpa [Finset.sum_apply] using hzero j
  rw [submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det T hz i (Fin.last d),
    Fin.succAbove_last, Units.smul_def, zsmul_eq_mul, abs_mul, ← Int.cast_abs,
    Int.abs_negOnePow, Int.cast_one, one_mul]

private theorem minor_limit (T : Matrix (Fin (d+1)) (Fin d) ℝ) (hzero : ∀ j, ∑ i, T i j = 0)
    (M : ℕ → Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hconv : ∀ i j, Tendsto (fun n : ℕ => (M n i j.succ : ℝ) / 2^n) atTop (𝓝 (T i j)))
    (i : Fin (d+1)) :
    Tendsto (fun n => (((M n).adjugate 0 i).natAbs : ℝ) / ((2:ℝ)^n)^d) atTop
      (𝓝 |(T.submatrix Fin.castSucc id).det|) := by
  let S (n : ℕ) : Matrix (Fin d) (Fin d) ℤ := (M n).submatrix i.succAbove Fin.succ
  let X (n : ℕ) : Matrix (Fin d) (Fin d) ℝ := ((2:ℝ)^n)⁻¹ • (S n).map (fun a : ℤ => (a:ℝ))
  have hX : Tendsto X atTop (𝓝 (T.submatrix i.succAbove id)) := by
    apply tendsto_pi_nhds.mpr; intro a
    apply tendsto_pi_nhds.mpr; intro b
    simpa [X, S, div_eq_inv_mul] using hconv (i.succAbove a) b
  have hh := ((continuous_id.matrix_det.tendsto _).comp hX).abs
  rw [← minor_abs T hzero i]
  convert hh using 1
  funext n
  simp [X, S, adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, ← Int.cast_det,
    Nat.cast_natAbs, Int.cast_abs, div_eq_inv_mul, inv_pow]

end Erdos1.Transfer
