import Submission.FlowCore

/-!
# Determinant of the root/splits flow chart

We first keep the root coordinate and replace each split variable by its
fair-split deviation. The resulting matrix is block unit triangular. In these
coordinates, success is the fair success probability times the root flow plus
a weighted sum of deviations. Replacing the root output by the star output is
therefore a second triangular matrix, now with root pivot `1 - t.prob / 2`.
-/

namespace Erdos1.TreeFlow
open Matrix

/-- Coefficient of the entering flow in each deviation, with all raw splits fixed. -/
private def rootRow : (t : Tree) → t.I → ℚ
  | .leaf _ => Empty.elim
  | .fork _ r => Sum.elim (fun _ => -1 / 2) (Sum.elim 0 (rootRow r))

/-- The split-to-deviation matrix with the entering flow held fixed. The new
split `s` enters the left subtree as `s` and the right subtree as `k - s`. -/
private def splitMat : (t : Tree) → Matrix t.I t.I ℚ
  | .leaf _ => 0
  | .fork l r => fromBlocks (1 : Matrix Unit Unit ℚ)
      (replicateRow Unit (Sum.elim (rootRow l) (-rootRow r))) 0
      (fromBlocks (splitMat l) 0 0 (splitMat r))

private theorem det_splitMat (t : Tree) : (splitMat t).det = 1 := by
  induction t with
  | leaf ok => exact det_isEmpty (n := Empty)
  | fork l r hl hr =>
    rw [splitMat]
    rw [Subsingleton.elim (instDecidableEqI (l.fork r))
      (inferInstance : DecidableEq (Unit ⊕ (l.I ⊕ r.I)))]
    erw [det_fromBlocks_zero₂₁]
    simp [hl, hr]

private theorem unit_row_apply {ι : Type*} (v : Unit → ℚ) (w : ι → ℚ) (i : ι) :
    (v ᵥ* replicateRow Unit w) i = v () * w i := by
  simp [vecMul, dotProduct]

private theorem dev_eq (t : Tree) (k : ℚ) (z : t.I → ℚ) (i : t.I) :
    t.dev k z i = k * rootRow t i + (z ᵥ* splitMat t) i := by
  induction t generalizing k with
  | leaf ok => exact Empty.elim i
  | fork l r hl hr =>
    rw [splitMat]
    erw [vecMul_fromBlocks]
    rcases i with u | (i | i)
    · cases u
      simp [Tree.dev, rootRow]
      ring!
    · simp [Tree.dev, rootRow, vecMul_fromBlocks, unit_row_apply, hl]
      rfl
    · simp [Tree.dev, rootRow, vecMul_fromBlocks, unit_row_apply, hr]
      ring!

/-- In deviation coordinates, each split sends `+x` to the left and `-x`
to the right, so its success coefficient is the difference in probabilities. -/
private def weights : (t : Tree) → t.I → ℚ
  | .leaf _ => Empty.elim
  | .fork l r => Sum.elim (fun _ => l.prob - r.prob) (Sum.elim (weights l) (weights r))

private theorem success_eq (t : Tree) (k : ℚ) (z : t.I → ℚ) :
    t.success k z = k * t.prob + t.dev k z ⬝ᵥ weights t := by
  induction t generalizing k with
  | leaf ok =>
    have h : (Tree.leaf ok).dev k z ⬝ᵥ weights (.leaf ok) = 0 := by
      change (∑ i : Empty, _) = 0
      exact Fintype.sum_empty _
    rw [h, add_zero]
    cases ok <;> simp [Tree.success, Tree.prob]
  | fork l r hl hr =>
    rw [Tree.success, hl, hr, Tree.prob]
    conv_rhs =>
      rw [dotProduct]
      change k * _ + ∑ i : Unit ⊕ (l.I ⊕ r.I), _
      erw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [Tree.dev, weights, Sum.elim_inl, Sum.elim_inr, dotProduct]
    ring

/-- First change of coordinates: `(k, z) ↦ (k, dev k z)`. -/
private def shear (t : Tree) : Matrix t.S t.S ℚ :=
  fromBlocks (1 : Matrix Unit Unit ℚ) (replicateRow Unit (rootRow t)) 0 (splitMat t)

private theorem vecMul_shear (t : Tree) (v : t.S → ℚ) :
    v ᵥ* shear t = Sum.elim (v ∘ Sum.inl) (t.dev (v (.inl ())) (v ∘ Sum.inr)) := by
  funext i
  cases i with
  | inl u => simp [shear, vecMul_fromBlocks]
  | inr i => simp [shear, vecMul_fromBlocks, unit_row_apply, dev_eq, Function.comp_apply]

/-- Second change of coordinates: keep all deviations and form the star output. -/
private noncomputable def starMat (t : Tree) : Matrix t.S t.S ℚ :=
  fromBlocks (replicateRow Unit (fun _ : Unit => 1 - t.prob / 2)) 0
    (replicateCol Unit ((-1 / 2 : ℚ) • weights t)) (1 : Matrix t.I t.I ℚ)

/-- A row-oriented square matrix for the flow chart, with its determinant. -/
theorem exists_chart (t : Tree) : ∃ B : Matrix t.S t.S ℚ,
    |B.det| = |1 - t.prob / 2| ∧ ∀ v : t.S → ℚ, v ᵥ* B = t.output v := by
  refine ⟨shear t * starMat t, ?_, ?_⟩
  · simp [det_mul, shear, starMat, det_splitMat]
  · intro v
    rw [← vecMul_vecMul, vecMul_shear]
    funext i
    cases i with
    | inl u =>
      cases u
      simp [starMat, vecMul_fromBlocks, unit_row_apply, -replicateCol_smul, mulVec_replicateCol_eq_const,
        Tree.output, success_eq, Function.comp_def]
      ring
    | inr i => simp [starMat, vecMul_fromBlocks, Tree.output, Function.comp_def]

end Erdos1.TreeFlow
