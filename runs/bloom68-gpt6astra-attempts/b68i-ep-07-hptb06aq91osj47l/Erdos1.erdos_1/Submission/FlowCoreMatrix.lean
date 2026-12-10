import Submission.FlowCoreConstruction

/-! The determinant of the recursive flow matrix. -/
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

namespace ErdosFlow.Recursive

open Matrix
open scoped BigOperators

/-- The monitor survival fraction. -/
noncomputable def survival : ℕ → ℝ
  | 0 => 1
  | k + 1 => survival k - survival k ^ 2 / 4

/-- The unit-diagonal real open matrix. -/
noncomputable def openReal (k : ℕ) : Matrix (Node k) (Node k) ℝ :=
  (1 / 2 : ℝ) • (openMatrix k).map (Int.castRingHom ℝ)

noncomputable def bypassReal (k : ℕ) : Node k → ℝ :=
  fun i => (bypass k i : ℝ) / 2

noncomputable def closedReal (k : ℕ) : Matrix (Node k) (Node k) ℝ :=
  openReal k - vecMulVec (inputVec ℝ k) (bypassReal k)

@[simp] theorem cast_inputVec (k : ℕ) (i : Node k) :
    (inputVec ℤ k i : ℝ) = inputVec ℝ k i := by
  simp only [inputVec, Pi.single_apply]
  split_ifs <;> simp

@[simp] theorem cast_monitorVec (k : ℕ) (i : Node k) :
    (monitorVec ℤ k i : ℝ) = monitorVec ℝ k i := by
  simp only [monitorVec, Pi.single_apply]
  split_ifs <;> simp

@[simp] theorem openReal_zero : openReal 0 = 1 := by
  ext i j
  cases i
  cases j
  norm_num [openReal, openMatrix, Node, Matrix.one_apply]

/-- The block recurrence for the normalized open matrix. -/
theorem openReal_succ (k : ℕ) :
    openReal (k + 1) =
      fromBlocks
        (fromBlocks (openReal k) 0
          (-vecMulVec (inputVec ℝ k) (bypassReal k + (1 / 2 : ℝ) • monitorVec ℝ k))
          (openReal k))
        0
        (fun _ => Sum.elim (-(1 / 2 : ℝ) • monitorVec ℝ k)
          (-(1 / 2 : ℝ) • monitorVec ℝ k))
        (fun _ _ => 1) := by
  ext i j
  rcases i with (i | i) | ⟨⟩ <;> rcases j with (j | j) | ⟨⟩
  all_goals simp [Node, openReal, openMatrix, bypassReal, vecMulVec]
  all_goals ring

@[simp] theorem bypassReal_zero : bypassReal 0 = 0 := by
  ext i
  simp [bypassReal, bypass]

theorem bypassReal_succ (k : ℕ) :
    bypassReal (k + 1) =
      Sum.elim (Sum.elim (0 : Node k → ℝ)
        (bypassReal k + (1 / 2 : ℝ) • monitorVec ℝ k)) (0 : Unit → ℝ) := by
  ext i
  rcases i with (i | i) | ⟨⟩
  all_goals simp [Node, bypassReal, bypass]
  all_goals ring

@[simp] theorem openReal_det (k : ℕ) : (openReal k).det = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [openReal_succ, Node, nodeFintype]
    rw [det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, ih]
    simp

@[simp] theorem openReal_mulVec_left (k : ℕ) (z : Node (k + 1) → ℝ) (i : Node k) :
    (openReal (k + 1) *ᵥ z) (Sum.inl (Sum.inl i)) =
      (openReal k *ᵥ left z) i := by
  simp [Node, nodeFintype, openReal_succ, mulVec, dotProduct, left, Fintype.sum_sum_type]

@[simp] theorem openReal_mulVec_right (k : ℕ) (z : Node (k + 1) → ℝ) (i : Node k) :
    (openReal (k + 1) *ᵥ z) (Sum.inl (Sum.inr i)) =
      (openReal k *ᵥ right z) i -
        inputVec ℝ k i * (bypassReal k ⬝ᵥ left z + left z (target k) / 2) := by
  simp [Node, nodeFintype, openReal_succ, mulVec, dotProduct, left, right,
    Fintype.sum_sum_type, vecMulVec, add_mul, mul_add, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, monitorVec, Pi.single_apply]
  ring

@[simp] theorem openReal_mulVec_last (k : ℕ) (z : Node (k + 1) → ℝ) (i : Unit) :
    (openReal (k + 1) *ᵥ z) (Sum.inr i) =
      z (Sum.inr ()) - left z (target k) / 2 - right z (target k) / 2 := by
  cases i
  simp [Node, nodeFintype, openReal_succ, mulVec, dotProduct, left, right,
    Fintype.sum_sum_type, monitorVec, Pi.single_apply, mul_assoc]
  ring

@[simp] theorem bypassReal_dot_succ (k : ℕ) (z : Node (k + 1) → ℝ) :
    bypassReal (k + 1) ⬝ᵥ z = bypassReal k ⬝ᵥ right z + right z (target k) / 2 := by
  simp [Node, nodeFintype, bypassReal_succ, dotProduct, right, Fintype.sum_sum_type,
    add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    monitorVec, Pi.single_apply]
  ring

/-- An explicit solution to the open system with one unit supplied at the input. -/
noncomputable def solution : (k : ℕ) → Node k → ℝ
  | 0 => fun _ => 1
  | k + 1 => Sum.elim
      (Sum.elim (solution k) ((1 - survival k / 2) • solution k))
      (fun _ => survival (k + 1))

@[simp] theorem solution_monitor (k : ℕ) : solution k (target k) = survival k := by
  cases k <;> rfl

@[simp] theorem solution_left (k : ℕ) : left (solution (k + 1)) = solution k := rfl

@[simp] theorem solution_right (k : ℕ) :
    right (solution (k + 1)) = (1 - survival k / 2) • solution k := rfl

/-- Both the open equation and the bypass fraction are established by block substitution. -/
theorem solution_equations (k : ℕ) :
    openReal k *ᵥ solution k = inputVec ℝ k ∧
      bypassReal k ⬝ᵥ solution k = 1 - survival k := by
  induction k with
  | zero =>
    constructor
    · ext i
      cases i
      simp [Node, solution, inputVec, source]
    · simp [survival]
  | succ k ih =>
    constructor
    · ext i
      rcases i with (i | i) | ⟨⟩
      · simpa using congrFun ih.1 i
      · simp [mulVec_smul, ih.1, ih.2]
        ring
      · simp only [openReal_mulVec_last, solution_left, solution_right, Pi.smul_apply,
          smul_eq_mul, solution_monitor, inputVec_last]
        change survival (k + 1) - survival k / 2 - (1 - survival k / 2) * survival k / 2 = 0
        rw [survival]
        ring
    · rw [bypassReal_dot_succ, solution_right]
      simp [dotProduct_smul, ih.2, survival]
      ring

@[simp] theorem solution_open (k : ℕ) :
    openReal k *ᵥ solution k = inputVec ℝ k := (solution_equations k).1

@[simp] theorem solution_bypass (k : ℕ) :
    bypassReal k ⬝ᵥ solution k = 1 - survival k := (solution_equations k).2

/-- The rank-one determinant identity in the form used for closing the bypass. -/
theorem det_one_sub_vecMulVec {ι : Type} [Fintype ι] [DecidableEq ι]
    (x e : ι → ℝ) : (1 - vecMulVec x e).det = 1 - e ⬝ᵥ x := by
  rw [sub_eq_add_neg, ← vecMulVec_neg, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, neg_dotProduct]
  rfl

@[simp] theorem closedReal_det (k : ℕ) : (closedReal k).det = survival k := by
  have hf : closedReal k = openReal k * (1 - vecMulVec (solution k) (bypassReal k)) := by
    rw [mul_sub, Matrix.mul_one, mul_vecMulVec, solution_open]
    rfl
  rw [hf, det_mul, openReal_det, one_mul, det_one_sub_vecMulVec, solution_bypass]
  ring

/-- Clearing the denominator recovers the integer matrix, exactly. -/
theorem closedBlock_cast (k : ℕ) :
    (closedBlock k).map (Int.castRingHom ℝ) = (2 : ℝ) • closedReal k := by
  ext i j
  simp [closedBlock, closedReal, openReal, bypassReal, vecMulVec]
  ring

/-- The nonsink integer determinant is `2^dimension` times the survival fraction. -/
theorem closedBlock_det (k : ℕ) :
    ((closedBlock k).det : ℝ) = (2 : ℝ) ^ Fintype.card (Node k) * survival k := by
  calc
    _ = ((closedBlock k).map (Int.castRingHom ℝ)).det := (Int.castRingHom ℝ).map_det _
    _ = _ := by rw [closedBlock_cast, det_smul, closedReal_det]

end ErdosFlow.Recursive
