import Mathlib

namespace E1Construction

open Matrix

/-- Extended Euclid on columns `j` and `p`. In row `p`, the pair `(a,b)` is
replaced by `(b % a, a)` until its first entry vanishes. The accumulated
right multiplier records the column operations and leaves other columns alone. -/
private theorem clearEntry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℤ) (p j : ι) (hjp : j ≠ p) :
    ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ (D * U) p j = 0 ∧
      ∀ i k, k ≠ j → k ≠ p → (D * U) i k = D i k := by
  by_cases ha : D p j = 0
  · exact ⟨1, by simp, by simpa using ha, by simp⟩
  · let T := transvection j p (-(D p p / D p j)) * swap ℤ j p
    have hrem : (D * T) p j = D p p % D p j := by
      simp [T, ← Matrix.mul_assoc, Int.emod_def, sub_eq_add_neg, mul_comm]
    have hT : IsUnit T.det := by
      simp only [T, det_mul, det_transvection_of_ne j p hjp, one_mul]
      exact isUnit_det_of_left_inverse (swap_mul_self j p)
    obtain ⟨V, hV, hz, hkeep⟩ := clearEntry (D * T) p j hjp
    refine ⟨T * V, by rw [det_mul]; exact hT.mul hV, ?_, ?_⟩
    · simpa only [← Matrix.mul_assoc] using hz
    · intro i k hkj hkp
      rw [← Matrix.mul_assoc, hkeep i k hkj hkp]
      simp [T, ← Matrix.mul_assoc, mul_swap_of_ne hkj hkp, hkp]
termination_by (D p j).natAbs
decreasing_by
  rw [hrem]
  exact EuclideanDomain.mod_lt _ ha

/-- Clear the entries of the pivot row in a finite set of nonpivot columns. -/
private theorem clearColumns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℤ) (p : ι) (s : Finset ι) (hp : p ∉ s) :
    ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ ∀ j ∈ s, (D * U) p j = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert j s hj ih =>
    have ⟨hpj, hps⟩ : p ≠ j ∧ p ∉ s := by simpa only [Finset.mem_insert, not_or] using hp
    obtain ⟨U, hU, hs⟩ := ih hps
    obtain ⟨V, hV, hz, hkeep⟩ := clearEntry (D * U) p j hpj.symm
    refine ⟨U * V, by rw [det_mul]; exact hU.mul hV, ?_⟩
    intro k hk
    rw [← Matrix.mul_assoc]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hz
    · exact (hkeep p k (hk.ne_of_notMem hj) (hk.ne_of_notMem hps)).trans (hs k hk)

/-- An integer matrix can be made upper triangular by a unimodular change
of columns, without changing its row coordinates. -/
theorem exists_upper {d : ℕ} (D : Matrix (Fin d) (Fin d) ℤ) :
    ∃ U : Matrix (Fin d) (Fin d) ℤ, IsUnit U.det ∧ ∀ i j, j < i → (D * U) i j = 0 := by
  induction d with
  | zero => exact ⟨1, by simp, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨U, hU, hrow⟩ := clearColumns D (Fin.last n) (Finset.univ.erase (Fin.last n)) (by simp)
    let X := D * U
    have hx (k : Fin n) : X (Fin.last n) k.castSucc = 0 :=
      hrow _ (Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last k).ne, Finset.mem_univ _⟩)
    obtain ⟨V, hV, hupper⟩ := ih (X.submatrix Fin.castSucc Fin.castSucc)
    -- Extend the smaller change of columns by the identity on the last column.
    let W := (fromBlocks V 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
    have hW : IsUnit W.det := by
      simpa only [W, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one] using hV
    have hentry (i : Fin (n + 1)) (j : Fin n) :
        (X * W) i j.castSucc = ∑ k : Fin n, X i k.castSucc * V k j := by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp [W, submatrix_apply]
    refine ⟨U * W, by rw [det_mul]; exact hU.mul hW, ?_⟩
    intro i j hij
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (hij.trans_le (Fin.le_last i)).ne
    rw [← Matrix.mul_assoc]
    change (X * W) i j.castSucc = 0
    rw [hentry]
    revert hij
    exact Fin.lastCases (by simp [hx]) (fun i' h => hupper i' j h) i

end E1Construction
