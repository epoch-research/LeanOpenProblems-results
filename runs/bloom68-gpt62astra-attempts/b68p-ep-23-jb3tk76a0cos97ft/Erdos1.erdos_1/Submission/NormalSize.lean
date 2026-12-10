import Submission.Perturb

namespace HeightConstruction

open Matrix Filter
open scoped Topology

/-- After dividing the last `m` columns by the dilation `s`, they are the
homogeneous columns plus `1/s` times the fixed error `pert C K`. -/
private noncomputable def scaledMatrix {m : ℕ} (C : IMat m) (K : ℕ) (i : Fin (m+1))
    (t : ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun r =>
  Fin.cons (if r = i then 1 else 0) (fun j =>
    (homogenize (fun k => C k j) r : ℝ) + t * (pert C K r j : ℝ))

/-- The homogeneous columns sum to zero down the rows. Adding all the top rows
to the last and expanding there leaves the minor `C`, with sign `(-1)^m`. -/
private theorem det_scaledMatrix_zero {m : ℕ} (C : IMat m) (K : ℕ) (i : Fin (m+1)) :
    (scaledMatrix C K i 0).det = (-1)^m * (C.det : ℝ) := by
  let M := scaledMatrix C K i 0
  have hsum (j : Fin (m+1)) (hj : j ≠ 0) : ∑ r, M r j = 0 := by
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j => simp [M, scaledMatrix, Fin.sum_univ_castSucc, homogenize]
  have hminor : M.submatrix (Fin.last m).succAbove (0 : Fin (m+1)).succAbove =
      C.map (Int.cast : ℤ → ℝ) := by
    ext r j
    simp [M, scaledMatrix, homogenize]
  change M.det = _
  rw [det_eq_sum_column_mul_submatrix_succAbove_succAbove_det M (Fin.last m) 0 hsum,
    hminor, ← Int.cast_det]
  simp [M, scaledMatrix]

private theorem det_scaledMatrix_inv {m : ℕ} (C : IMat m) (K : ℕ) (i : Fin (m+1))
    (s : ℕ) (hs : s ≠ 0) :
    (scaledMatrix C K i (s : ℝ)⁻¹).det = (normal C (↑(s+K) : ℤ) i : ℝ) / (s : ℝ)^m := by
  let A := prependCol (fun r => if r = i then 1 else 0) (pert C (↑(s+K) : ℤ))
  let w : Fin (m+1) → ℝ := Fin.cons 1 fun _ => (s : ℝ)⁻¹
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hscale : scaledMatrix C K i (s : ℝ)⁻¹ =
      Matrix.of (fun r j => w j * (A.map (Int.cast : ℤ → ℝ)) r j) := by
    ext r j
    cases j using Fin.cases with
    | zero => simp [scaledMatrix, w, A, prependCol]
    | succ j =>
      simp [scaledMatrix, w, A, prependCol, pert]
      field_simp
      ring
  rw [hscale, det_mul_row, ← Int.cast_det]
  simp [w, Fin.prod_univ_succ, div_eq_mul_inv, mul_comm, A, normal]

private theorem normal_ratio_tendsto {m : ℕ} (C : IMat m) (K : ℕ) (i : Fin (m+1)) :
    Tendsto (fun l : ℕ => ((normal C (↑(2^l+K : ℕ) : ℤ) i).natAbs : ℝ) / ((2 : ℝ)^l)^m)
      atTop (𝓝 (C.det.natAbs : ℝ)) := by
  have hc : Continuous (scaledMatrix C K i) := by
    apply continuous_matrix
    intro r j
    cases j using Fin.cases with
    | zero => simpa [scaledMatrix] using (continuous_const (y := if r = i then (1 : ℝ) else 0))
    | succ j => simp only [scaledMatrix, Fin.cons_succ]; fun_prop
  have hinv : Tendsto (fun l : ℕ => ((2 : ℝ)^l)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (by norm_num)
  have hval (l : ℕ) : |(scaledMatrix C K i ((2 : ℝ)^l)⁻¹).det| =
      ((normal C (↑(2^l+K : ℕ) : ℤ) i).natAbs : ℝ) / ((2 : ℝ)^l)^m := by
    have h := det_scaledMatrix_inv C K i (2^l) (by positivity)
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    rw [h, abs_div, abs_of_pos (by positivity : 0 < ((2 : ℝ)^l)^m)]
    simp
  have hzero : |(scaledMatrix C K i 0).det| = (C.det.natAbs : ℝ) := by
    simp [det_scaledMatrix_zero, abs_mul, abs_pow]
  simpa only [Function.comp_def, hval, hzero] using (hc.matrix_det.abs.tendsto 0).comp hinv

/-- A single large enough dyadic scale bounds every component of the normal. -/
theorem normal_size {m : ℕ} (C : IMat m) (hdet : C.det ≠ 0) (K : ℕ) :
    ∃ l : ℕ, ∀ i, (normal C (↑(2^l+K : ℕ) : ℤ) i).natAbs ≤ 4 * C.det.natAbs * 2^(l*m) := by
  have hpos : 0 < (C.det.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hdet
  have hb (i : Fin (m+1)) : ∀ᶠ l : ℕ in atTop,
      (normal C (↑(2^l+K : ℕ) : ℤ) i).natAbs ≤ 4 * C.det.natAbs * 2^(l*m) := by
    filter_upwards [(normal_ratio_tendsto C K i).eventually_lt_const
      (show (C.det.natAbs : ℝ) < 4 * (C.det.natAbs : ℝ) by linarith)] with l hl
    have h := (div_lt_iff₀ (by positivity : 0 < ((2 : ℝ)^l)^m)).mp hl
    rw [← pow_mul] at h
    exact_mod_cast h.le
  exact (eventually_all.mpr hb).exists

end HeightConstruction
