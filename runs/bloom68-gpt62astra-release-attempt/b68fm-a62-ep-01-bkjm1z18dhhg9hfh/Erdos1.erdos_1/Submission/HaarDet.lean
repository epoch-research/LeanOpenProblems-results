import Submission.HaarDefs

/-! # Determinant of the padded Haar matrix -/

namespace HaarCube

open Matrix

private theorem card_children (b : ℕ) :
    Fintype.card (Ix (b + 1)) = Fintype.card (Ix b) + Fintype.card (Ix b) :=
  Fintype.card_sum

private theorem sum_children (b : ℕ) (v : Ix (b + 1) → ℤ) :
    (∑ j, v j) = (∑ j : Ix b, v (.inl j)) + ∑ j : Ix b, v (.inr j) :=
  Fintype.sum_sum_type v

private theorem haar_root (b : ℕ) (j : Ix b) : haar b (root b) j = 1 := by
  induction b with
  | zero => rfl
  | succ b ih => cases j with
    | inl j => exact ih j
    | inr j => exact if_pos rfl

private theorem haar_row_sum (b : ℕ) (i : Ix b) :
    (∑ j, haar b i j) = if i = root b then (Fintype.card (Ix b) : ℤ) else 0 := by
  induction b with
  | zero =>
    cases i
    simp [Ix, haar, root]
    rfl
  | succ b ih =>
    rw [sum_children, card_children]
    cases i with
    | inl i => by_cases hi : i = root b <;> simp [Ix, haar, root, ih, hi]
    | inr i => by_cases hi : i = root b <;> simp [Ix, haar, root, ih, hi]

/-- Subtract the total row from the new contrast row. The result is block upper
triangular, and the right child's total row has acquired the factor `-2`. -/
private theorem haar_det_succ (b : ℕ) :
    (haar (b + 1)).det = -2 * (haar b).det * (haar b).det := by
  let M : Matrix (Ix b ⊕ Ix b) (Ix b ⊕ Ix b) ℤ := haar (b + 1)
  let l : Ix b ⊕ Ix b := .inl (root b)
  let r : Ix b ⊕ Ix b := .inr (root b)
  let E : Matrix (Ix b) (Ix b) ℤ := fun i _ => if i = root b then 1 else 0
  have htri : M.updateRow r (M r + (-1 : ℤ) • M l) =
      fromBlocks (haar b) E 0 ((haar b).updateRow (root b) ((-2 : ℤ) • (haar b) (root b))) := by
    ext i j
    rw [updateRow_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    cases i with
    | inl i => cases j <;> simp [fromBlocks, M, r, E, haar]
    | inr i => cases j <;> by_cases hi : i = root b <;>
        simp [fromBlocks, M, l, r, E, haar, hi, haar_root]
  have h := det_updateRow_add_smul_self M (i := r) (j := l) Sum.inr_ne_inl (-1)
  rw [htri] at h
  erw [det_fromBlocks_zero₂₁, det_updateRow_smul, updateRow_eq_self] at h
  have hM : (haar (b+1)).det = M.det := by
    unfold M
    congr 1
  rw [hM]
  rw [← h]
  ring

private theorem haar_det_abs (b : ℕ) :
    2 * |(haar b).det| = (2 : ℤ) ^ Fintype.card (Ix b) := by
  induction b with
  | zero =>
    let : Unique (Ix 0) := inferInstanceAs (Unique Unit)
    have h : (haar 0).det = 1 := det_unique (haar 0)
    rw [h]
    change 2 * |(1 : ℤ)| = 2 ^ Fintype.card Unit
    simp
  | succ b ih =>
    rw [haar_det_succ, card_children, pow_add, ← ih, abs_mul, abs_mul]
    norm_num
    ring

/-- Sum Cramer's rule for the transpose over all leaves: only the coefficient of
its total row survives, since all other Haar rows have sum zero. -/
private theorem det_update_root (b : ℕ) (v : Ix b → ℤ) :
    (Fintype.card (Ix b) : ℤ) * ((haar b).updateRow (root b) v).det =
      (haar b).det * ∑ j, v j := by
  let c := (haar b)ᵀ.cramer v
  have hc : (haar b)ᵀ *ᵥ c = (haar b).det • v := by
    rw [← det_transpose (haar b)]
    exact mulVec_cramer _ _
  calc
    _ = ∑ i, (∑ j, haar b i j) * c i := by
      simp [haar_row_sum, ite_mul, c, cramer_transpose_apply]
    _ = ∑ j, ((haar b)ᵀ *ᵥ c) j := by
      simp only [Finset.sum_mul, mulVec_apply_eq_sum, transpose_apply]
      rw [Finset.sum_comm]
    _ = _ := by simp [hc, Finset.mul_sum]

/-- Pull the column weights out of the lower diagonal block. Each such weight
multiplied by its corresponding upper diagonal entry is exactly two. -/
private theorem block_det_scaled (b d : ℕ) :
    (Fintype.card (Ix b) : ℤ) * (blockMat b d).det =
      (2 : ℤ) ^ Fintype.card (Ix b) * ((haar b).det *
        (2 * (Fintype.card (Ix b) : ℤ) - ((active b d).card : ℤ))) := by
  let s := active b d
  let p : Ix b → ℤ := fun j => if j ∈ s then 1 else 2
  let q : Ix b → ℤ := fun j => if j ∈ s then 2 else 1
  let U := (haar b).updateRow (root b) p
  have hpq (j : Ix b) : p j * q j = 2 := by
    by_cases hj : j ∈ s <;> simp [p, q, hj]
  have hbot : (fun i j : Ix b => if i = root b then (2 : ℤ) else haar b i j * q j) =
      U * diagonal q := by
    ext i j
    rw [mul_diagonal]
    unfold U
    rw [updateRow_apply]
    by_cases hi : i = root b <;> simp [hi, hpq]
  have hd : (blockMat b d).det = (2 : ℤ) ^ Fintype.card (Ix b) * U.det := by
    unfold blockMat
    erw [det_fromBlocks_zero₁₂]
    change (diagonal p).det * det (fun i j : Ix b =>
      if i = root b then (2 : ℤ) else haar b i j * q j) = _
    rw [hbot, det_mul, det_diagonal, det_diagonal]
    calc
      _ = ((∏ j, p j) * ∏ j, q j) * U.det := by ring
      _ = _ := by rw [← Finset.prod_mul_distrib]; simp [hpq]
  have hp (j : Ix b) : p j = 2 - (if j ∈ s then 1 else 0) := by
    by_cases hj : j ∈ s <;> simp [p, hj]
  have hsum : (∑ j, p j) = 2 * (Fintype.card (Ix b) : ℤ) - (s.card : ℤ) := by
    simp_rw [hp, Finset.sum_sub_distrib]
    rw [Fintype.sum_ite_mem s (fun _ => (1 : ℤ))]
    simp [mul_comm]
  rw [hd, mul_left_comm, show (Fintype.card (Ix b) : ℤ) * U.det = _ from det_update_root b p,
    hsum]

theorem block_det (b d : ℕ) :
    (((blockMat b d).det.natAbs : ℕ) : ℝ) / (2 : ℝ) ^ (Fintype.card (Ix b ⊕ Ix b)) =
      1 - ((active b d).card : ℝ) / (2 * (Fintype.card (Ix b) : ℝ)) := by
  let k := Fintype.card (Ix b)
  let a := (active b d).card
  have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨root b⟩
  have ha : a ≤ k := Finset.card_le_univ _
  have hn : 0 ≤ 2 * (k : ℤ) - (a : ℤ) := by omega
  have h : (k : ℤ) * |(blockMat b d).det| =
      (2 : ℤ) ^ k * (|(haar b).det| * (2 * (k : ℤ) - a)) := by
    have hs : (k : ℤ) * (blockMat b d).det =
        (2 : ℤ) ^ k * ((haar b).det * (2 * (k : ℤ) - a)) := block_det_scaled b d
    simpa only [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℤ) ≤ k),
      abs_of_nonneg hn, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] using
      congrArg abs hs
  have hclear : 2 * (k : ℤ) * |(blockMat b d).det| =
      (2 : ℤ) ^ (k + k) * (2 * (k : ℤ) - a) := by
    calc
      _ = 2 * ((k : ℤ) * |(blockMat b d).det|) := mul_assoc ..
      _ = 2 ^ k * (2 * |(haar b).det|) * (2 * (k : ℤ) - a) := by rw [h]; ring
      _ = _ := by rw [haar_det_abs, pow_add]
  have hreal : 2 * (k : ℝ) * ((blockMat b d).det.natAbs : ℝ) =
      (2 : ℝ) ^ (k + k) * (2 * (k : ℝ) - a) := by
    rw [Nat.cast_natAbs]
    exact_mod_cast hclear
  rw [Fintype.card_sum]
  change ((blockMat b d).det.natAbs : ℝ) / (2 : ℝ) ^ (k + k) = 1 - (a : ℝ) / (2 * (k : ℝ))
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp [hk']
  linear_combination hreal

end HaarCube
