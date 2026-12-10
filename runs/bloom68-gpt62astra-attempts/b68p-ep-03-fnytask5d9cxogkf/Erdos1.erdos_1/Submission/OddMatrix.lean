import Submission.BlockGuard

/-! The cyclic half-shift matrix for the mixed odd block. -/

namespace DSS

open Matrix

private def halfShift (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  1 + (1/2 : ℚ) • (finRotate n).permMatrix ℚ

private lemma halfShift_mulVec {n : ℕ} (y : Fin n → ℚ) (i : Fin n) :
    (halfShift n *ᵥ y) i = y i + y (finRotate n i) / 2 := by
  rw [halfShift, add_mulVec, one_mulVec, smul_mulVec, permMatrix_mulVec]
  change y i + (1/2 : ℚ) * y (finRotate n i) = _
  ring

private lemma halfShift_sum {n : ℕ} (y : Fin n → ℚ) :
    ∑ i, (halfShift n *ᵥ y) i = (3/2 : ℚ) * ∑ i, y i := by
  simp_rw [halfShift_mulVec]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Equiv.sum_comp (finRotate n) y]
  ring

private lemma rotate_castSucc {n : ℕ} (i : Fin n) :
    finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt

/-- Read the first `n` entries as a list, leaving the last coordinate as the
endpoint. Removing the first entry removes exactly one edge of the path. -/
private lemma list_path {n : ℕ} (v : Fin (n+1) → ℝ) (a : Fin n → ℤ)
    (ha : ∀ i, v i.castSucc = (a i : ℝ))
    (he : ∀ i : Fin n, |v i.castSucc + v i.succ / 2| < 1) :
    OddBlock.front (v (Fin.last n)) (List.ofFn a) = v 0 ∧
    OddBlock.path (v (Fin.last n)) (List.ofFn a) := by
  induction n with
  | zero => simp [OddBlock.front, OddBlock.path]
  | succ n ih =>
    obtain ⟨hf, hp⟩ := ih (fun i => v i.succ) (fun i => a i.succ)
      (fun i => ha i.succ) (fun i => he i.succ)
    rw [List.ofFn_succ]
    refine ⟨(ha 0).symm, ?_, hp⟩
    change |(a 0 : ℝ) + OddBlock.front (v (Fin.last n).succ) (List.ofFn fun i => a i.succ) / 2| < 1
    rw [hf, ← ha 0]
    exact he 0

private lemma halfShift_guard (k : ℕ) (y : Fin (2*k+1) → ℚ)
    (hy : ∀ i : Fin (2*k), ∃ a : ℤ, y i.castSucc = (a : ℚ))
    (h : ∀ i, |(halfShift (2*k+1) *ᵥ y) i| < 1) :
    |∑ i, y i| < 1 ∧ ((∑ i, y i) = 0 → y = 0) := by
  choose a ha using hy
  let v (i : Fin (2*k+1)) : ℝ := y i
  have hv (i : Fin (2*k)) : v i.castSucc = (a i : ℝ) := by
    dsimp [v]
    exact_mod_cast ha i
  have edge (i : Fin (2*k+1)) : |v i + v (finRotate _ i) / 2| < 1 := by
    dsimp [v]
    exact_mod_cast (halfShift_mulVec y i ▸ h i)
  obtain ⟨hf, hp⟩ := list_path v a hv (fun i => by
    simpa only [rotate_castSucc] using edge i.castSucc)
  have hc : |v (Fin.last (2*k)) + OddBlock.front (v (Fin.last (2*k))) (List.ofFn a) / 2| < 1 := by
    rw [hf]
    simpa only [finRotate_last] using edge (Fin.last (2*k))
  obtain ⟨bound, ker⟩ := OddBlock.mixed_block_guard (k := k) (List.length_ofFn (f := a)) hp hc
  have total : OddBlock.total (v (Fin.last (2*k))) (List.ofFn a) = ((∑ i, y i : ℚ) : ℝ) := calc
    _ = (∑ i, (a i : ℝ)) + v (Fin.last (2*k)) := by simp [OddBlock.total, List.sum_ofFn]
    _ = (∑ i : Fin (2*k), v i.castSucc) + v (Fin.last (2*k)) := by simp_rw [hv]
    _ = ∑ i, v i := (Fin.sum_univ_castSucc v).symm
    _ = _ := by simp [v]
  rw [total] at bound ker
  refine ⟨by exact_mod_cast bound, ?_⟩
  intro hz
  obtain ⟨hs, ha0⟩ := ker (by simp [hz])
  funext i
  change y i = 0
  refine Fin.lastCases ?_ (fun j => ?_) i
  · dsimp [v] at hs
    exact_mod_cast hs
  · rw [ha j, (List.forall_mem_ofFn_iff.mp ha0) j, Int.cast_zero]

private lemma halfShift_apply {n : ℕ} (i j : Fin n) :
    halfShift n i j = (if i = j then 1 else 0) + (if finRotate n i = j then 1/2 else 0) := by
  simp only [halfShift, Matrix.add_apply, one_apply, Matrix.smul_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

/-- Dropping the last row and last column leaves an upper triangular matrix
with ones on the diagonal. -/
private lemma det_drop_last (n : ℕ) :
    ((halfShift (n+1)).submatrix Fin.castSucc Fin.castSucc).det = 1 := by
  have upper : ((halfShift (n+1)).submatrix Fin.castSucc Fin.castSucc).IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    have h : i.succ ≠ j.castSucc := (Fin.castSucc_lt_succ_iff.mpr hj.le).ne'
    simp only [submatrix_apply, halfShift_apply, rotate_castSucc, Fin.castSucc_inj,
      if_neg hj.ne', if_neg h, add_zero]
  rw [det_of_isUpperTriangular upper]
  simp only [submatrix_apply, halfShift_apply, rotate_castSucc, if_true,
    if_neg Fin.castSucc_lt_succ.ne', add_zero, Finset.prod_const_one]

/-- Dropping the last row and first column instead leaves a lower triangular
matrix with halves on the diagonal. -/
private lemma det_drop_first (n : ℕ) :
    ((halfShift (n+1)).submatrix Fin.castSucc Fin.succ).det = (1/2 : ℚ)^n := by
  have lower : ((halfShift (n+1)).submatrix Fin.castSucc Fin.succ).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have h : i.castSucc ≠ j.succ := (Fin.castSucc_lt_succ_iff.mpr hij.le).ne
    simp only [submatrix_apply, halfShift_apply, rotate_castSucc, Fin.succ_inj,
      if_neg hij.ne, if_neg h, add_zero]
  rw [det_of_isLowerTriangular _ lower]
  simp only [submatrix_apply, halfShift_apply, rotate_castSucc, if_true,
    if_neg Fin.castSucc_lt_succ.ne, zero_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma halfShift_det (k : ℕ) (hk : 0 < k) :
    (halfShift (2*k+1)).det = 1 + (1/2 : ℚ)^(2*k+1) := by
  let l := Fin.last (2*k)
  have hl : l ≠ 0 := (Fin.ne_iff_vne _ _).mpr (show 2*k ≠ 0 by omega)
  -- In the last row only columns `l` and `0` contribute. Both cofactors have positive sign.
  rw [det_succ_row _ l,
    ← Finset.sum_subset (Finset.subset_univ ({l, 0} : Finset (Fin (2*k+1)))) ?_]
  · rw [Finset.sum_insert (by simpa using hl), Finset.sum_singleton]
    simp only [l, halfShift_apply, finRotate_last, if_true, if_neg hl, if_neg hl.symm,
      add_zero, zero_add, Fin.val_last, Fin.val_zero, Fin.succAbove_last, Fin.succAbove_zero,
      det_drop_last, det_drop_first, mul_one]
    rw [pow_add, (even_two_mul k).neg_one_pow, pow_succ]
    ring
  · intro j _ hj
    have hn : j ≠ l ∧ j ≠ 0 := by simpa using hj
    simp only [l, halfShift_apply, finRotate_last, if_neg hn.1.symm, if_neg hn.2.symm,
      add_zero, mul_zero, zero_mul]

/-- A rational odd block with one unrestricted input and integral preceding coordinates. -/
theorem odd_matrix (k : ℕ) (hk : 0 < k) :
    ∃ T : Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℚ,
      T.det = 1 + (1/2 : ℚ)^(2*k+1) ∧
      (∀ y : Fin (2*k+1) → ℚ, ∑ i, (T *ᵥ y) i = (3/2 : ℚ) * ∑ i, y i) ∧
      (∀ y : Fin (2*k+1) → ℚ, (∀ i : Fin (2*k), ∃ a : ℤ, y i.castSucc = (a : ℚ)) →
        (∀ i, |(T *ᵥ y) i| < 1) → |∑ i, y i| < 1 ∧ ((∑ i, y i) = 0 → y = 0)) :=
  ⟨halfShift (2*k+1), halfShift_det k hk, halfShift_sum, halfShift_guard k⟩

end DSS
