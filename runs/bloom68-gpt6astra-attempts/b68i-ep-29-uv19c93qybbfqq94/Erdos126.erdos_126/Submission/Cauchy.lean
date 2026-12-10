import FormalConjecturesUtil

/-!
# The normalized Cauchy determinant

The determinant of `2 * x i / (x i + x j)` is the product of the squared
ratios of pairwise differences to pairwise sums.  The algebraic identity
only requires the pairwise sums to be nonzero.
-/

namespace Erdos126Aux

open scoped BigOperators
open Finset Matrix

/-- The row-normalized Cauchy matrix. -/
def cauchyMatrix {K : Type*} [Field K] {r : ℕ} (x : Fin r → K) :
    Matrix (Fin r) (Fin r) K :=
  .of fun i j => 2 * x i / (x i + x j)

private theorem det_succ_of_one {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (h : M 0 0 = 1) :
    M.det = Matrix.det (.of fun i j : Fin n =>
      M i.succ j.succ - M i.succ 0 * M 0 j.succ) := by
  classical
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    .of fun i j => if i = 0 then M i j else M i j - M i 0 * M 0 j
  have hdet : A.det = M.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun i => if i = 0 then 0 else -M i 0) 0
    · simp
    · intro i j
      dsimp [A]
      split_ifs <;> ring
  rw [← hdet, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [A, h, Matrix.submatrix]

private theorem cauchy_schur_entry {K : Type*} [Field K]
    (a b c : K) (hab : a + b ≠ 0) (hac : a + c ≠ 0) (hbc : b + c ≠ 0) :
    2 * b / (b + c) - (2 * b / (b + a)) * (2 * a / (a + c)) =
      ((b - a) / (a + b)) * (((c - a) / (a + c)) * (2 * b / (b + c))) := by
  have hba : b + a ≠ 0 := by simpa [add_comm] using hab
  field_simp
  ring

/-- Cauchy's double-alternant identity for the normalized symmetric matrix.
No ordering or distinctness hypotheses are needed for the identity. -/
theorem det_cauchyMatrix {K : Type*} [Field K] {r : ℕ} (x : Fin r → K)
    (hsum : ∀ i j, x i + x j ≠ 0) :
    (cauchyMatrix x).det =
      ∏ i, ∏ j ∈ Finset.Ioi i, ((x j - x i) / (x i + x j)) ^ 2 := by
  classical
  induction r with
  | zero => simp [Matrix.det_isEmpty]
  | succ n ih =>
    let y : Fin n → K := fun i => x i.succ
    let f : Fin n → K := fun i => (x i.succ - x 0) / (x 0 + x i.succ)
    have h00 : cauchyMatrix x 0 0 = 1 := by
      dsimp [cauchyMatrix]
      rw [two_mul, div_self (hsum 0 0)]
    have hschur : (Matrix.of fun i j : Fin n =>
        cauchyMatrix x i.succ j.succ -
          cauchyMatrix x i.succ 0 * cauchyMatrix x 0 j.succ) =
        (Matrix.of fun i j : Fin n => f i * (f j * cauchyMatrix y i j)) := by
      ext i j
      exact cauchy_schur_entry (x 0) (x i.succ) (x j.succ)
        (hsum 0 i.succ) (hsum 0 j.succ) (hsum i.succ j.succ)
    rw [det_succ_of_one (cauchyMatrix x) h00, hschur]
    have hcol := Matrix.det_mul_column f (Matrix.of fun i j => f j * cauchyMatrix y i j)
    simp only [Matrix.of_apply] at hcol
    rw [hcol, Matrix.det_mul_row]
    rw [ih y (fun i j => hsum i.succ j.succ)]
    simp only [Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ]
    dsimp [f, y]
    rw [Finset.prod_pow]
    ring

/-- Product of the sums over unordered pairs. -/
def pairSumProd {R : Type*} [CommSemiring R] {r : ℕ} (x : Fin r → R) : R :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (x i + x j)

/-- Product of the increasing-index differences over unordered pairs. -/
def pairDiffProd {R : Type*} [CommRing R] {r : ℕ} (x : Fin r → R) : R :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i)

theorem pairSumProd_ne_zero {K : Type*} [Field K] {r : ℕ} (x : Fin r → K)
    (hsum : ∀ i j, x i + x j ≠ 0) : pairSumProd x ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => hsum i j)

/-- The Cauchy determinant as the square of a quotient of products. -/
theorem det_cauchyMatrix_eq_div_sq {K : Type*} [Field K] {r : ℕ}
    (x : Fin r → K) (hsum : ∀ i j, x i + x j ≠ 0) :
    (cauchyMatrix x).det = (pairDiffProd x / pairSumProd x) ^ 2 := by
  rw [det_cauchyMatrix x hsum]
  simp only [pairDiffProd, pairSumProd, Finset.prod_pow, Finset.prod_div_distrib]

/-- The cleared-denominator Cauchy determinant identity. -/
theorem det_cauchyMatrix_mul_pairSumProd_sq {K : Type*} [Field K] {r : ℕ}
    (x : Fin r → K) (hsum : ∀ i j, x i + x j ≠ 0) :
    (cauchyMatrix x).det * pairSumProd x ^ 2 = pairDiffProd x ^ 2 := by
  rw [det_cauchyMatrix_eq_div_sq x hsum, div_pow,
    div_mul_cancel₀ _ (pow_ne_zero _ (pairSumProd_ne_zero x hsum))]

/-- Distinct positive rationals give a strictly positive Cauchy determinant,
regardless of their indexing order. -/
theorem det_cauchyMatrix_pos_of_injective {r : ℕ} (x : Fin r → ℚ)
    (hinj : Function.Injective x) (hpos : ∀ i, 0 < x i) :
    0 < (cauchyMatrix x).det := by
  rw [det_cauchyMatrix x (fun i j => ne_of_gt (add_pos (hpos i) (hpos j)))]
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  apply sq_pos_of_ne_zero
  apply div_ne_zero
  · exact sub_ne_zero.mpr (hinj.ne (ne_of_gt (Finset.mem_Ioi.mp hj)))
  · exact ne_of_gt (add_pos (hpos i) (hpos j))

/-- The determinant is positive for a strictly increasing positive rational sequence. -/
theorem det_cauchyMatrix_pos {r : ℕ} (x : Fin r → ℚ)
    (hmono : StrictMono x) (hpos : ∀ i, 0 < x i) :
    0 < (cauchyMatrix x).det :=
  det_cauchyMatrix_pos_of_injective x hmono.injective hpos

private theorem cauchy_ratio_sq_bounds {a b : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    0 < ((b - a) / (a + b)) ^ 2 ∧ ((b - a) / (a + b)) ^ 2 < 1 := by
  have hqpos : 0 < (b - a) / (a + b) := div_pos (sub_pos.mpr hab) (add_pos ha hb)
  have hqlt : (b - a) / (a + b) < 1 := by
    apply (div_lt_one (add_pos ha hb)).mpr
    linarith
  exact ⟨pow_pos hqpos 2, pow_lt_one₀ hqpos.le hqlt (by decide)⟩

/-- For at least two distinct positive rationals in increasing order,
the normalized Cauchy determinant is strictly less than one. -/
theorem det_cauchyMatrix_lt_one {r : ℕ} (x : Fin r → ℚ)
    (hmono : StrictMono x) (hpos : ∀ i, 0 < x i) (hr : 2 ≤ r) :
    (cauchyMatrix x).det < 1 := by
  have hsmall (i j : Fin r) (hij : i < j) :=
    cauchy_ratio_sq_bounds (hpos i) (hpos j) (hmono hij)
  rw [det_cauchyMatrix x (fun i j => ne_of_gt (add_pos (hpos i) (hpos j))),
    Finset.prod_sigma']
  calc
    _ < ∏ p ∈ (Finset.univ.sigma (fun i : Fin r => Finset.Ioi i)), (1 : ℚ) := by
      apply Finset.prod_lt_prod
      · rintro ⟨i, j⟩ hp
        exact (hsmall i j (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2)).1
      · rintro ⟨i, j⟩ hp
        exact (hsmall i j (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2)).2.le
      · let i0 : Fin r := ⟨0, by omega⟩
        let i1 : Fin r := ⟨1, by omega⟩
        have h01 : i0 < i1 := by simp [i0, i1]
        exact ⟨⟨i0, i1⟩, by simp [h01], (hsmall i0 i1 h01).2⟩
    _ = 1 := by simp

/-- Cleared-denominator identity after scaling all matrix entries by `c`. -/
theorem det_smul_cauchyMatrix_mul_pairSumProd_sq {K : Type*} [Field K] {r : ℕ}
    (x : Fin r → K) (hsum : ∀ i j, x i + x j ≠ 0) (c : K) :
    (c • cauchyMatrix x).det * pairSumProd x ^ 2 = c ^ r * pairDiffProd x ^ 2 := by
  rw [Matrix.det_smul, Fintype.card_fin, mul_assoc,
    det_cauchyMatrix_mul_pairSumProd_sq x hsum]

/-- If multiplication by a positive natural `L` clears every entry denominator,
the scaled determinant is a positive natural smaller than `L ^ r`.
The last equality is the cleared product identity used for divisibility. -/
theorem exists_nat_scaled_cauchyMatrix_det {r : ℕ} (x : Fin r → ℚ)
    (hmono : StrictMono x) (hpos : ∀ i, 0 < x i) (hr : 2 ≤ r)
    (L : ℕ) (hL : 0 < L)
    (hintegral : ∀ i j, ∃ z : ℤ, (z : ℚ) = (L : ℚ) * cauchyMatrix x i j) :
    ∃ Z : ℕ, 0 < Z ∧ Z < L ^ r ∧
      (Z : ℚ) = ((L : ℚ) • cauchyMatrix x).det ∧
      (Z : ℚ) * pairSumProd x ^ 2 = (L : ℚ) ^ r * pairDiffProd x ^ 2 := by
  classical
  choose A hA using hintegral
  let M : Matrix (Fin r) (Fin r) ℤ := .of A
  have hmap : M.map (fun z : ℤ => (z : ℚ)) = (L : ℚ) • cauchyMatrix x := by
    ext i j
    simpa [M] using hA i j
  have hdet : (M.det : ℚ) = ((L : ℚ) • cauchyMatrix x).det := by
    rw [Int.cast_det, hmap]
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hscaled : ((L : ℚ) • cauchyMatrix x).det =
      (L : ℚ) ^ r * (cauchyMatrix x).det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hscaledpos : 0 < ((L : ℚ) • cauchyMatrix x).det := by
    rw [hscaled]
    exact mul_pos (pow_pos hLq r) (det_cauchyMatrix_pos x hmono hpos)
  have hscaledlt : ((L : ℚ) • cauchyMatrix x).det < (L ^ r : ℕ) := by
    rw [hscaled, Nat.cast_pow]
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (det_cauchyMatrix_lt_one x hmono hpos hr) (pow_pos hLq r)
  have hMpos : 0 < M.det := by
    have : (0 : ℚ) < (M.det : ℚ) := hdet.symm ▸ hscaledpos
    exact_mod_cast this
  let Z : ℕ := M.det.toNat
  have hZint : (Z : ℤ) = M.det := Int.toNat_of_nonneg hMpos.le
  have hZrat : (Z : ℚ) = ((L : ℚ) • cauchyMatrix x).det := by
    rw [← hdet, ← hZint]
    norm_cast
  refine ⟨Z, ?_, ?_, hZrat, ?_⟩
  · have : (0 : ℚ) < (Z : ℚ) := hZrat.symm ▸ hscaledpos
    exact_mod_cast this
  · have : (Z : ℚ) < (L ^ r : ℕ) := hZrat.symm ▸ hscaledlt
    exact_mod_cast this
  · rw [hZrat]
    exact det_smul_cauchyMatrix_mul_pairSumProd_sq x
      (fun i j => ne_of_gt (add_pos (hpos i) (hpos j))) (L : ℚ)

end Erdos126Aux
