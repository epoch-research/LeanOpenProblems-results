import FormalConjecturesUtil

/-! Matrix algebra for replacing a single input in each block by an old matrix row,
while leaving the other inputs unchanged.  Order the nonterminal and terminal inputs
separately to display the resulting block triangular determinant. -/

namespace CyclicPack

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

private def slotEquiv (I : Type*) (n : ℕ) : (I × Fin n) ⊕ I ≃ I × Fin (n+1) where
  toFun := Sum.elim (fun p => (p.1, p.2.castSucc)) (fun i => (i, Fin.last n))
  invFun := fun p => Fin.lastCases (Sum.inr p.1) (fun j => Sum.inl (p.1,j)) p.2
  left_inv := by rintro (p|i) <;> simp
  right_inv := by
    rintro ⟨i,j⟩
    induction j using Fin.lastCases <;> simp

private def minusBlockSum (n : ℕ) : Matrix I (I × Fin n) ℚ :=
  fun i p => if p.1 = i then -1 else 0

/-- Core substitution before the cyclic matrix in each block. -/
def liftCoreMat (n : ℕ) (A : Matrix I I ℚ) : Matrix (I × Fin (n+1)) (I × Fin (n+1)) ℚ :=
  Matrix.reindex (slotEquiv I n) (slotEquiv I n) (Matrix.fromBlocks 1 0 (minusBlockSum n) A)

@[simp] theorem det_liftCoreMat (n : ℕ) (A : Matrix I I ℚ) : (liftCoreMat n A).det = A.det := by
  rw [liftCoreMat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

@[simp] theorem liftCoreMat_mulVec_castSucc (n : ℕ) (A : Matrix I I ℚ)
    (x : I × Fin (n+1) → ℚ) (i : I) (j : Fin n) :
    ((liftCoreMat n A) *ᵥ x) (i,j.castSucc) = x (i,j.castSucc) := by
  rw [liftCoreMat, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec]
  simp [slotEquiv, Function.comp_def]

@[simp] theorem liftCoreMat_mulVec_last (n : ℕ) (A : Matrix I I ℚ)
    (x : I × Fin (n+1) → ℚ) (i : I) :
    ((liftCoreMat n A) *ᵥ x) (i,Fin.last n) = (A *ᵥ (fun l => x (l,Fin.last n))) i -
      ∑ j : Fin n, x (i,j.castSucc) := by
  rw [liftCoreMat, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec]
  simp [slotEquiv, Function.comp_def, minusBlockSum, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, ite_mul, sub_eq_neg_add, Finset.sum_ite_irrel]

theorem liftCoreMat_sum_mulVec (n : ℕ) (A : Matrix I I ℚ)
    (x : I × Fin (n+1) → ℚ) (i : I) :
    ∑ j : Fin (n+1), ((liftCoreMat n A) *ᵥ x) (i,j) = (A *ᵥ (fun l => x (l, Fin.last n))) i := by
  simp [Fin.sum_univ_castSucc]

/-- Core column sums are concentrated in terminal slots. -/
theorem liftCoreMat_colSum (n : ℕ) (A : Matrix I I ℚ) (l : I) (j : Fin (n+1)) :
    (∑ p, liftCoreMat n A p (l,j)) = if j = Fin.last n then ∑ i, A i l else 0 := by
  let x : I × Fin (n+1) → ℚ := Pi.single (l,j) 1
  have H : (∑ p, liftCoreMat n A p (l,j)) = ∑ i : I, (A *ᵥ fun k => x (k, Fin.last n)) i := by
    calc
      _ = ∑ p, ((liftCoreMat n A) *ᵥ x) p := by simp [x]
      _ = _ := by rw [Fintype.sum_prod_type]; simp only [liftCoreMat_sum_mulVec]
  rw [H]
  by_cases h : j = Fin.last n
  · subst j; simp [x, Pi.single_apply, Matrix.mulVec, dotProduct]
  · simp [x, h, Ne.symm h, Matrix.mulVec, dotProduct]

end CyclicPack