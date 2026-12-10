import Submission.PackingDefs

/-! # Odd cyclic packings

We add half of the cyclic shift to the identity. Cutting the cycle at row zero
leaves two triangular cofactors. For the open-cube test, we cut at the same
site and bound the sum of the alternating prefix of nonzero integer inputs.
-/

namespace E1

private def cycleMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => (if j = i then 1 else 0) + (if j = (finRotate (n + 1)).symm i then 1 / 2 else 0)

private theorem prev_zero (n : ℕ) : (finRotate (n + 1)).symm 0 = Fin.last n :=
  (Equiv.symm_apply_eq _).2 (finRotate_last.symm)

private theorem prev_succ {n : ℕ} (i : Fin n) : (finRotate (n + 1)).symm i.succ = i.castSucc :=
  (Equiv.symm_apply_eq _).2 (finRotate_of_lt i.isLt).symm

private theorem cycle_row_zero {n : ℕ} (j : Fin (n + 1)) :
    cycleMatrix n 0 j = (if j = 0 then 1 else 0) + (if j = Fin.last n then 1 / 2 else 0) := by
  simp only [cycleMatrix, prev_zero]

private theorem cycle_row_succ {n : ℕ} (i : Fin n) (j : Fin (n + 1)) :
    cycleMatrix n i.succ j = (if j = i.succ then 1 else 0) +
      (if j = i.castSucc then 1 / 2 else 0) := by
  simp only [cycleMatrix, prev_succ]

private theorem cycle_colSum (n : ℕ) : ColSum (cycleMatrix n) (3 / 2) := by
  intro j
  simp only [cycleMatrix, Equiv.eq_symm_apply, Finset.sum_add_distrib]
  norm_num

private theorem cycle_mulVec {n : ℕ} (x : Fin (n + 1) → ℚ) (i : Fin (n + 1)) :
    ((cycleMatrix n).mulVec x) i = x i + (1 / 2) * x ((finRotate (n + 1)).symm i) := by
  simp [Matrix.mulVec, dotProduct, cycleMatrix, add_mul, ite_mul, Finset.sum_add_distrib]

/-- The cofactor at the identity entry is lower triangular with diagonal one. -/
private theorem cycle_minor_zero (n : ℕ) :
    ((cycleMatrix n).submatrix Fin.succ Fin.succ).det = 1 := by
  have ht : ((cycleMatrix n).submatrix Fin.succ Fin.succ).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hne : j.succ ≠ i.castSucc :=
      ne_of_gt (Fin.castSucc_lt_succ.trans (Fin.succ_lt_succ_iff.2 hij))
    simp [Matrix.submatrix_apply, cycle_row_succ, hne, hij.ne']
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp [Matrix.submatrix_apply, cycle_row_succ, Fin.castSucc_lt_succ.ne']

/-- The cofactor at the wraparound entry is upper triangular with diagonal one half. -/
private theorem cycle_minor_last (n : ℕ) :
    ((cycleMatrix n).submatrix Fin.succ Fin.castSucc).det = (1 / 2) ^ n := by
  have ht : ((cycleMatrix n).submatrix Fin.succ Fin.castSucc).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    have hne : j.castSucc ≠ i.succ :=
      ne_of_lt (Fin.castSucc_lt_succ.trans (Fin.succ_lt_succ_iff.2 hji))
    simp [Matrix.submatrix_apply, cycle_row_succ, hne, hji.ne]
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [Matrix.submatrix_apply, cycle_row_succ, Fin.castSucc_lt_succ.ne]

private theorem cycle_det (k : ℕ) :
    (cycleMatrix (2 * k)).det = 1 + (1 / 2) ^ (2 * k + 1) := by
  rw [Matrix.det_succ_row_zero]
  simp [cycle_row_zero, mul_add, add_mul, mul_ite, ite_mul, Finset.sum_add_distrib,
    cycle_minor_zero, cycle_minor_last, pow_succ, mul_comm]

/-- The open-cube constraints on the path following the mark (no wraparound row). -/
private def Path {n : ℕ} (x : Fin (n + 1) → ℚ) : Prop :=
  ∀ i : Fin n, (∃ z : ℤ, x i.succ = (z : ℚ)) ∧ |x i.succ + (1 / 2) * x i.castSucc| < 1

private theorem path_neg {n : ℕ} {x : Fin (n + 1) → ℚ} (h : Path x) : Path (-x) := by
  intro i
  obtain ⟨⟨z, hz⟩, hi⟩ := h i
  refine ⟨⟨-z, by simp [hz]⟩, ?_⟩
  simpa only [Pi.neg_apply, mul_neg, ← neg_add, abs_neg] using hi

/-- Following a nonnegative input, an integer entry cannot be positive. If the
input is at most one, the only nonzero choice is `-1`, requiring positive input. -/
private theorem path_step {a b : ℚ} (ha : 0 ≤ a) (hint : ∃ z : ℤ, b = (z : ℚ))
    (h : |b + (1 / 2) * a| < 1) :
    b ≤ 0 ∧ (a ≤ 1 → b = 0 ∨ (0 < a ∧ b = -1)) := by
  obtain ⟨z, rfl⟩ := hint
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  have hlt : z < 1 := by exact_mod_cast (show (z : ℚ) < 1 by linarith)
  constructor
  · exact_mod_cast (show z ≤ 0 by omega)
  · intro ha'
    have hgt : -2 < z := by exact_mod_cast (show (-2 : ℚ) < z by linarith)
    rcases (show z = 0 ∨ z = -1 by omega) with rfl | rfl
    · simp
    · right
      norm_num at hl ⊢
      linarith

/-- With a nonnegative first value, signs alternate until the first zero.
For a first value at most one the alternating prefix contributes `0` or `-1`
to the sum of the remaining entries; `-1` requires a positive first value. -/
private theorem path_bounds {n : ℕ} {x : Fin (n + 1) → ℚ} (hx : Path x) (ha : 0 ≤ x 0) :
    0 ≤ (-1 : ℚ) ^ n * x (Fin.last n) ∧
    (x 0 ≤ 1 → (∑ i : Fin n, x i.succ) = 0 ∨
      (0 < x 0 ∧ (∑ i : Fin n, x i.succ) = -1)) := by
  induction n with
  | zero => simp [ha]
  | succ n ih =>
    let y : Fin (n + 1) → ℚ := fun i => -x i.succ
    have hy : Path y := path_neg (x := fun i : Fin (n + 1) => x i.succ) (fun i => hx i.succ)
    have hb := path_step (a := x 0) (b := x (Fin.succ 0)) ha (hx 0).1 (hx 0).2
    obtain ⟨hend, hsum⟩ := ih hy (neg_nonneg.mpr hb.1)
    constructor
    · simpa [y, pow_succ, Fin.succ_last] using hend
    · intro ha'
      have hfirst := hb.2 ha'
      have hy_le : y 0 ≤ 1 := by
        change -x (Fin.succ 0) ≤ 1
        rcases hfirst with h | ⟨_, h⟩ <;> rw [h] <;> norm_num
      have hrest := hsum hy_le
      simp only [y, Finset.sum_neg_distrib] at hrest
      simp only [Fin.sum_univ_succ]
      grind

/-- An even number of steps leaves the last input nonnegative, so the
wraparound row bounds the mark itself, before we use the prefix sum bound. -/
private theorem cycle_nonneg_bounds {k : ℕ} {x : Fin (2 * k + 1) → ℚ} (hx : Path x)
    (hc : |x 0 + (1 / 2) * x (Fin.last (2 * k))| < 1) (ha : 0 ≤ x 0) :
    |x 0| < 1 ∧ |∑ i, x i| < 1 := by
  obtain ⟨hend, hsum⟩ := path_bounds hx ha
  have hlast : 0 ≤ x (Fin.last (2 * k)) := by simpa using hend
  have hm : x 0 < 1 := by linarith [(abs_lt.mp hc).2]
  refine ⟨by rwa [abs_of_nonneg ha], ?_⟩
  rw [Fin.sum_univ_succ, abs_lt]
  rcases hsum hm.le with hs | ⟨hpos, hs⟩ <;> rw [hs] <;> constructor <;> linarith

private theorem cycle_bounds {k : ℕ} {x : Fin (2 * k + 1) → ℚ}
    (hint : ∀ i, i ≠ 0 → ∃ z : ℤ, x i = (z : ℚ))
    (h : ∀ i, |((cycleMatrix (2 * k)).mulVec x) i| < 1) : |x 0| < 1 ∧ |∑ i, x i| < 1 := by
  have hp : Path x := by
    intro i
    exact ⟨hint i.succ i.succ_ne_zero, by simpa only [cycle_mulVec, prev_succ] using h i.succ⟩
  have hc : |x 0 + (1 / 2) * x (Fin.last (2 * k))| < 1 := by
    simpa only [cycle_mulVec, prev_zero] using h 0
  rcases le_total 0 (x 0) with ha | ha
  · exact cycle_nonneg_bounds hp hc ha
  · have hc' : |(-x) 0 + (1 / 2) * (-x) (Fin.last (2 * k))| < 1 := by
      simpa only [Pi.neg_apply, mul_neg, ← neg_add, abs_neg] using hc
    have hb := cycle_nonneg_bounds (path_neg hp) hc' (neg_nonneg.mpr ha)
    simpa only [Pi.neg_apply, Finset.sum_neg_distrib, abs_neg] using hb

private theorem cycle_marked (k : ℕ) : Marked (cycleMatrix (2 * k)) 0 :=
  fun _ hint h => (cycle_bounds hint h).2

private theorem int_cube_zero {z : ℤ} (h : |(z : ℚ)| < 1) : z = 0 := by
  have hi : |z| < 1 := by exact_mod_cast h
  rw [abs_lt] at hi
  omega

private theorem cycle_packed (k : ℕ) : Packed (cycleMatrix (2 * k)) := by
  intro z h
  have hm := (cycle_bounds (x := fun i => (z i : ℚ)) (fun i _ => ⟨z i, rfl⟩) h).1
  funext i
  change z i = 0
  induction i using Fin.induction with
  | zero => exact int_cube_zero hm
  | succ j hj =>
    apply int_cube_zero
    simpa only [cycle_mulVec, prev_succ, hj, Int.cast_zero, mul_zero, add_zero] using h j.succ


/-- Odd cycles give packings with column sum `3 / 2` and determinant arbitrarily close to one. -/
theorem cyclePacking (e : ℚ) (he : 0 < e) : HasPacking (3 / 2) e := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he (show (1 / 2 : ℚ) < 1 by norm_num)
  let k := n + 1
  have hsize : n ≤ 2 * k + 1 := by dsimp [k]; omega
  have hsmall : (1 / 2 : ℚ) ^ (2 * k + 1) < e :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hsize) hn
  refine ⟨2 * k, cycleMatrix (2 * k), 0, cycle_packed k, cycle_marked k, cycle_colSum _, ?_, ?_⟩
  · rw [cycle_det]
    positivity
  · rw [cycle_det]
    exact add_lt_add_right hsmall 1

end E1
