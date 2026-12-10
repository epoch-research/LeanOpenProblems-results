import Submission.FlowCoreMatrix

/-!
# Small separated integer flow matrices

The recursive integer zero detector gives the separation condition. The open
block matrices have determinant one; closing the bypass is a rank-one update
whose determinant is the monitor survival fraction. The recurrence for that
fraction tends to zero. No primitive-lattice conversion is used in this file.
-/
set_option backward.isDefEq.respectTransparency false

namespace ErdosFlow

open Matrix
open scoped BigOperators

namespace Recursive

/-- The survival fraction stays positive and at most one. -/
theorem survival_pos_le_one (k : ℕ) : 0 < survival k ∧ survival k ≤ 1 := by
  induction k with
  | zero => norm_num [survival]
  | succ k ih =>
    have hs : survival k ^ 2 ≤ survival k := by
      nlinarith [mul_le_mul_of_nonneg_left ih.2 ih.1.le]
    rw [survival]
    constructor <;> nlinarith [sq_nonneg (survival k)]

/-- The reciprocal increases by at least one after scaling by four. -/
theorem survival_reciprocal_bound (k : ℕ) : (k : ℝ) + 4 ≤ 4 / survival k := by
  induction k with
  | zero => norm_num [survival]
  | succ k ih =>
    have hp := (survival_pos_le_one k).1
    have hp' := (survival_pos_le_one (k + 1)).1
    have he : (4 / survival k + 1) * survival (k + 1) = 4 - survival k ^ 2 / 4 := by
      rw [survival]
      field_simp [ne_of_gt hp]
      ring
    have hs : 4 / survival k + 1 ≤ 4 / survival (k + 1) := by
      apply (le_div_iff₀ hp').mpr
      rw [he]
      nlinarith [sq_nonneg (survival k)]
    push_cast
    linarith

/-- An explicit, all-depth upper bound tending to zero. -/
theorem survival_bound (k : ℕ) : survival k ≤ 4 / ((k : ℝ) + 4) := by
  have hk : 0 < (k : ℝ) + 4 := by positivity
  have hp := (survival_pos_le_one k).1
  apply (le_div_iff₀ hk).mpr
  have h := (le_div_iff₀ hp).mp (survival_reciprocal_bound k)
  simpa [mul_comm] using h

theorem survival_arbitrarily_small (c : ℝ) (hc : 0 < c) :
    ∃ k, survival k < c := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / c)
  refine ⟨k, lt_of_le_of_lt (survival_bound k) ?_⟩
  apply (div_lt_iff₀ (show 0 < (k : ℝ) + 4 by positivity)).mpr
  have hkc : 4 < (k : ℝ) * c := (div_lt_iff₀ hc).mp hk
  nlinarith

/-- The same enumeration is used on rows and columns of the square block. -/
noncomputable def nodeEquiv (k : ℕ) : Fin (Fintype.card (Node k)) ≃ Node k :=
  (Fintype.equivFin (Node k)).symm

/-- Sink first, followed by the common vertex enumeration. -/
noncomputable def rowEquiv (k : ℕ) :
    Fin (Fintype.card (Node k) + 1) ≃ Option (Node k) :=
  (finSuccEquiv _).trans (Equiv.optionCongr (nodeEquiv k))

@[simp] theorem rowEquiv_zero (k : ℕ) : rowEquiv k 0 = none := by
  simp [rowEquiv, Equiv.optionCongr]

@[simp] theorem rowEquiv_succ (k : ℕ) (i : Fin (Fintype.card (Node k))) :
    rowEquiv k i.succ = some (nodeEquiv k i) := by
  simp [rowEquiv, Equiv.optionCongr]

/-- The integer witness with the indexing required by the common specification. -/
noncomputable def finMatrix (k : ℕ) :
    Matrix (Fin (Fintype.card (Node k) + 1)) (Fin (Fintype.card (Node k))) ℤ :=
  (fullMatrix k).submatrix (rowEquiv k) (nodeEquiv k)

theorem finMatrix_separated (k : ℕ) : Separated (finMatrix k) := by
  intro z hz
  have h := fullMatrix_separated k (z ∘ (nodeEquiv k).symm) (by
    intro i
    have hi := hz ((rowEquiv k).symm i)
    simpa [finMatrix, submatrix_mulVec_equiv] using hi)
  funext j
  have hj := congrFun h (nodeEquiv k j)
  simpa using hj

@[simp] theorem finMatrix_colsum (k : ℕ) (j : Fin (Fintype.card (Node k))) :
    ∑ i, finMatrix k i j = 0 := by
  change ∑ i, fullMatrix k (rowEquiv k i) (nodeEquiv k j) = 0
  exact ((rowEquiv k).sum_comp (fun i => fullMatrix k i (nodeEquiv k j))).trans
    (fullMatrix_colsum k _)

@[simp] theorem lowerBlock_finMatrix (k : ℕ) :
    lowerBlock (finMatrix k) = (closedBlock k).submatrix (nodeEquiv k) (nodeEquiv k) := by
  ext i j
  simp [lowerBlock, finMatrix, submatrix_apply, fullMatrix]

/-- Simultaneous reindexing does not introduce an orientation sign. -/
theorem finMatrix_det (k : ℕ) :
    ((lowerBlock (finMatrix k)).det : ℝ) =
      (2 : ℝ) ^ Fintype.card (Node k) * survival k := by
  rw [lowerBlock_finMatrix, det_submatrix_equiv_self, closedBlock_det]

end Recursive

/-- For every positive constant, a separated column-conservative integer matrix
has a positive nonsink determinant smaller than that constant times `2^n`. -/
theorem exists_small_separated (c : ℝ) (hc : 0 < c) :
    ∃ (n : ℕ) (C : Matrix (Fin (n + 1)) (Fin n) ℤ),
      0 < n ∧ Separated C ∧ (∀ j, ∑ i, C i j = 0) ∧
        0 < ((lowerBlock C).det : ℝ) ∧
          ((lowerBlock C).det : ℝ) < c * (2 : ℝ) ^ n := by
  obtain ⟨k, hk⟩ := Recursive.survival_arbitrarily_small c hc
  refine ⟨Fintype.card (Recursive.Node k), Recursive.finMatrix k, ?_,
    Recursive.finMatrix_separated k, Recursive.finMatrix_colsum k, ?_, ?_⟩
  · exact Fintype.card_pos_iff.mpr ⟨Recursive.source k⟩
  · rw [Recursive.finMatrix_det]
    exact mul_pos (pow_pos (by norm_num) _) (Recursive.survival_pos_le_one k).1
  · rw [Recursive.finMatrix_det]
    simpa [mul_comm] using mul_lt_mul_of_pos_left hk
      (pow_pos (show (0 : ℝ) < 2 by norm_num) (Fintype.card (Recursive.Node k)))

end ErdosFlow
