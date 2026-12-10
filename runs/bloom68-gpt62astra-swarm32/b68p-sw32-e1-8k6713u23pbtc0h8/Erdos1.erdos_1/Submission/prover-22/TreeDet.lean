import Submission.TreeFrame

/-! # Determinant of the closed stopping-tree matrix -/
open Matrix
namespace ErdosOne
private theorem det_rankOne_feedback {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (x v : ι → ℚ) :
    (A + vecMulVec (A *ᵥ x) v).det = A.det * (1 + v ⬝ᵥ x) := by
  have he : A + vecMulVec (A *ᵥ x) v = A * (1 + vecMulVec x v) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec]
  rw [he, Matrix.det_mul, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]

private theorem det_feedback_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (u v : ι → ℤ) (x : ι → ℚ)
    (hx : A.map ((↑) : ℤ → ℚ) *ᵥ x = fun i => (u i : ℚ)) :
    ((A + vecMulVec u v).det : ℚ) = (A.det : ℚ) * (1 + (fun i => (v i : ℚ)) ⬝ᵥ x) := by
  rw [Int.cast_det, Int.cast_det]
  have hm : (A + vecMulVec u v).map ((↑) : ℤ → ℚ) =
      A.map ((↑) : ℤ → ℚ) + vecMulVec (fun i => (u i : ℚ)) (fun i => (v i : ℚ)) := by
    ext i j
    simp [Matrix.vecMulVec, Matrix.add_apply]
  rw [hm, ← hx]
  apply det_rankOne_feedback

private theorem sum_fork {α : Type} [AddCommMonoid α] (l r : HitTree)
    (f : treeIdx (.fork l r) → α) :
    ∑ i, f i = f (.inl ()) + ((∑ i, f (.inr (.inl i))) + ∑ j, f (.inr (.inr j))) := by
  change (∑ i : Unit ⊕ (treeIdx l ⊕ treeIdx r), f i) = _
  have h := Fintype.sum_sum_type (α₁ := Unit) (α₂ := treeIdx l ⊕ treeIdx r) f
  simpa [Fintype.sum_sum_type] using h

/-- Rational solution of the open-frame equations `treeMat *ᵥ x = input`. -/
private def solution : (t : HitTree) → treeIdx t → ℚ
  | .good => fun _ => -(1/2)
  | .bad => Empty.elim
  | .fork l r => Sum.elim (fun _ => -(1/2))
      (Sum.elim (fun i => solution l i / 2) (fun i => solution r i / 2))

private theorem solution_spec (t : HitTree) :
    (treeMat t).map ((↑) : ℤ → ℚ) *ᵥ solution t = (fun i => (input t i : ℚ)) := by
  induction t with
  | good =>
    funext i
    change (∑ j : Unit, ((2:ℤ) : ℚ) * -(1/2)) = ((-1:ℤ):ℚ)
    norm_num
  | bad => funext i; exact Empty.elim i
  | fork l r hl hr =>
    funext i
    simp only [Matrix.mulVec, dotProduct, sum_fork, Matrix.map_apply]
    match i with
    | .inl _ =>
      simp [treeMat, solution, input]
    | .inr (.inl i) =>
      have hl' := congrFun hl i
      simp [Matrix.mulVec, dotProduct] at hl'
      simp [treeMat, solution, input,
        ←mul_div_assoc, ←Finset.sum_div, hl']
      ring
    | .inr (.inr i) =>
      have hr' := congrFun hr i
      simp [Matrix.mulVec, dotProduct] at hr'
      simp [treeMat, solution, input,
        ←mul_div_assoc, ←Finset.sum_div, hr']
      ring

private theorem solution_ret (t : HitTree) :
    (fun i => (ret t i : ℚ)) ⬝ᵥ solution t = -t.mass/2 := by
  induction t with
  | good =>
    change (∑ j : Unit, ((1:ℤ) : ℚ) * -(1/2)) = -(1:ℚ)/2
    norm_num
  | bad =>
    change (∑ j : Empty, _) = -(0:ℚ)/2
    simp
  | fork l r hl hr =>
    simp only [dotProduct] at hl hr
    simp only [dotProduct, sum_fork]
    simp [solution, ret, HitTree.mass, ←mul_div_assoc,
      ←Finset.sum_div, hl, hr]
    ring

private theorem treeMat_det (t : HitTree) : (treeMat t).det = 2 ^ Fintype.card (treeIdx t) := by
  induction t with
  | good =>
    change (of (fun (_ _ : Unit) => (2:ℤ))).det = 2^Fintype.card Unit
    simp [Matrix.det_unique]
  | bad =>
    change (0 : Matrix Empty Empty ℤ).det = 2^Fintype.card Empty
    simp
  | fork l r hl hr =>
    have hinner := Matrix.det_fromBlocks_zero₁₂ (treeMat l) 0 (treeMat r)
    have hdet := Matrix.det_fromBlocks_zero₁₂ (of fun (_ _ : Unit) => (2:ℤ))
      (of fun i (_ : Unit) => Sum.elim (input l) (-input r) i)
      (fromBlocks (treeMat l) 0 0 (treeMat r))
    have hc : Fintype.card (treeIdx (.fork l r)) = 1 + (Fintype.card (treeIdx l) + Fintype.card (treeIdx r)) := by
      change Fintype.card (Unit ⊕ (treeIdx l ⊕ treeIdx r)) = _
      simp
    change (treeMat (.fork l r)).det = _
    calc (treeMat (.fork l r)).det = _ := hdet
         _ = _ := by simp only [hinner, hl, hr, hc, pow_add, pow_one, Matrix.det_unique, Matrix.of_apply]

/-- Exact determinant after feeding the return of the tree back to its root. -/
theorem closeMat_det (t : HitTree) :
    ((closeMat t).det : ℚ) = (2:ℚ)^Fintype.card (treeIdx t) * (1-t.mass/2) := by
  rw [closeMat, det_feedback_int _ _ _ _ (solution_spec t), solution_ret, treeMat_det]
  push_cast
  ring

end ErdosOne
