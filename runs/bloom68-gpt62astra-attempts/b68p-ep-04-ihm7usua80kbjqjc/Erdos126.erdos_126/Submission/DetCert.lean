import Submission.RatioDefs

/-!
# A Cauchy determinant certificate for Erdős 126

Eliminating a unit pivot in the matrix with entries `1 + r (x i) (x j)` gives
a recurrence for its determinant. Scaling by the common denominator then
realizes the scaled off-diagonal product as the determinant of an integer matrix.
-/

namespace Erdos126.Aux

/-- The row-scaled Cauchy matrix. For positive inputs its entries are `2 * x i / (x i + x j)`. -/
private def cauchy {n : ℕ} (x : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j ↦ 1 + r (x i) (x j)

private theorem pivot_entry {a b z : ℕ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    (1 + r a b) - (1 + r a z) * (1 + r z b) = r a z * (1 + r a b) * r b z := by
  have h := r_identity hz ha hb
  rw [r_swap a z, r_swap b z] at h
  rw [r_swap b z]
  linear_combination h

/-- Split off the last index. Its Schur complement is the smaller Cauchy matrix
multiplied on both sides by the same diagonal matrix. -/
private theorem det_cauchy_step {n : ℕ} (x : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < x i) :
    (cauchy x).det = (cauchy (fun i : Fin n ↦ x i.castSucc)).det *
      (∏ i : Fin n, r (x i.castSucc) (x (Fin.last n))) ^ 2 := by
  let y (i : Fin n) := x i.castSucc
  let z := x (Fin.last n)
  let d (i : Fin n) := r (y i) z
  let B : Matrix (Fin n) (Fin 1) ℚ := Matrix.of fun i _ ↦ 1 + r (y i) z
  let C : Matrix (Fin 1) (Fin n) ℚ := Matrix.of fun _ j ↦ 1 + r z (y j)
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  have hblock : (cauchy x).submatrix e e = Matrix.fromBlocks (cauchy y) B C 1 := by
    ext (i | i) (j | j)
    · rfl
    · rw [Fin.eq_zero j]; rfl
    · rw [Fin.eq_zero i]; rfl
    · rw [Fin.eq_zero i, Fin.eq_zero j]
      change 1 + r z z = (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0
      simp [r_self]
  have hschur : cauchy y - B * C = Matrix.diagonal d * cauchy y * Matrix.diagonal d := by
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    exact pivot_entry (hpos i.castSucc) (hpos j.castSucc) (hpos (Fin.last n))
  change (cauchy x).det = (cauchy y).det * (∏ i, d i) ^ 2
  rw [← Matrix.det_submatrix_equiv_self e (cauchy x), hblock, Matrix.det_fromBlocks_one₂₂,
    hschur, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  ring

/-- Write the off-diagonal product with a neutral factor on the diagonal, to
allow each full product to split at the last index. -/
private def pairs {n : ℕ} (x : Fin n → ℕ) : ℚ :=
  ∏ i, ∏ j, if i = j then 1 else |r (x i) (x j)|

private theorem pairs_step {n : ℕ} (x : Fin (n + 1) → ℕ) :
    pairs x = pairs (fun i : Fin n ↦ x i.castSucc) *
      (∏ i : Fin n, r (x i.castSucc) (x (Fin.last n))) ^ 2 := by
  have hlast (i : Fin n) : Fin.last n ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  have hswap (i : Fin n) : |r (x (Fin.last n)) (x i.castSucc)| =
      |r (x i.castSucc) (x (Fin.last n))| := by rw [r_swap (x i.castSucc) (x (Fin.last n)), abs_neg]
  simp only [pairs, Fin.prod_univ_castSucc, Fin.castSucc_inj, Fin.castSucc_ne_last, hlast,
    if_false, if_true, hswap, mul_one, Finset.prod_mul_distrib]
  rw [mul_assoc, ← sq, ← Finset.abs_prod, sq_abs]

private theorem pairs_eq_offdiag {n : ℕ} (x : Fin n → ℕ) :
    pairs x = ∏ i, ∏ j ∈ Finset.univ.erase i, |r (x i) (x j)| := by
  unfold pairs
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let f (j : Fin n) : ℚ := if i = j then 1 else |r (x i) (x j)|
  change (∏ j, f j) = _
  rw [← Finset.prod_erase Finset.univ (f := f) (a := i) (by simp [f])]
  exact Finset.prod_congr rfl fun j hj ↦ if_neg (Finset.ne_of_mem_erase hj).symm

private theorem det_cauchy {n : ℕ} (x : Fin n → ℕ) (hpos : ∀ i, 0 < x i) :
    (cauchy x).det = ∏ i, ∏ j ∈ Finset.univ.erase i, |r (x i) (x j)| := by
  rw [← pairs_eq_offdiag x]
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    rw [det_cauchy_step x hpos, pairs_step x, ih _ (fun i ↦ hpos i.castSucc)]

/-- An integral representative of `L * (1 + q)` when the denominator of `q` divides `L`. -/
private def clearedEntry (L : ℕ) (q : ℚ) : ℤ :=
  (L : ℤ) + ((L / q.den : ℕ) : ℤ) * q.num

private theorem cast_clearedEntry {L : ℕ} {q : ℚ} (h : q.den ∣ L) :
    (clearedEntry L q : ℚ) = (L : ℚ) * (1 + q) := by
  simp only [clearedEntry, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [← Rat.den_mul_eq_num q, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel h, mul_add, mul_one]

/-- The determinant of the denominator-cleared Cauchy matrix is a positive
integer and equals the scaled product of the absolute signed ratios. -/
theorem det_certificate {m L : ℕ} (x : Fin m → ℕ) (hx : Function.Injective x)
    (hpos : ∀ i, 0 < x i) (hL : 0 < L) (hden : ∀ i j, (r (x i) (x j)).den ∣ L) :
    ∃ I : ℕ, 0 < I ∧ I ≤ L ^ m ∧ (I : ℚ) = (L : ℚ) ^ m *
      ∏ i : Fin m, ∏ j ∈ (Finset.univ.erase i), |r (x i) (x j)| := by
  let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j ↦ clearedEntry L (r (x i) (x j))
  have hM : M.map (fun z ↦ (z : ℚ)) = (L : ℚ) • cauchy x := by
    ext i j
    exact cast_clearedEntry (hden i j)
  let P : ℚ := ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, |r (x i) (x j)|
  have hdet : (M.det : ℚ) = (L : ℚ) ^ m * P := by
    rw [Int.cast_det, hM, Matrix.det_smul, Fintype.card_fin, det_cauchy x hpos]
  have hrow (i : Fin m) : 0 < ∏ j ∈ Finset.univ.erase i, |r (x i) (x j)| :=
    Finset.prod_pos fun j hj ↦ abs_pos.mpr (r_ne_zero (hx.ne (Finset.ne_of_mem_erase hj).symm))
  have hP : 0 < P := Finset.prod_pos fun i _ ↦ hrow i
  have hP_le : P ≤ 1 := Finset.prod_le_one (fun i _ ↦ (hrow i).le) fun i _ ↦
    Finset.prod_le_one (fun j _ ↦ abs_nonneg _) fun j _ ↦ (r_abs_lt_one (hpos i) (hpos j)).le
  have hpow : 0 < (L : ℚ) ^ m := pow_pos (by exact_mod_cast hL) _
  have hdet_pos : 0 < M.det := by
    exact_mod_cast (hdet.symm ▸ mul_pos hpow hP : (0 : ℚ) < M.det)
  have hI : (M.det.toNat : ℚ) = (L : ℚ) ^ m * P := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hdet_pos.le, hdet]
  refine ⟨M.det.toNat, Int.pos_iff_toNat_pos.mp hdet_pos, ?_, hI⟩
  exact_mod_cast hI.le.trans (mul_le_of_le_one_right hpow.le hP_le)

end Erdos126.Aux
