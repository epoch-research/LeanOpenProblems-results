import FormalConjecturesUtil

/-! Reindex a sum-zero lattice with a distinguished free coordinate and discard
that coordinate. -/
namespace CyclicPack

open Matrix

/-- Reindex and extract the separated, rank-`d` rectangular matrix from a square
matrix whose last missing parameter records the sum. -/
theorem extractAnchor {I : Type*} [Fintype I] [DecidableEq I]
    (a : I) (A : Matrix I I ℚ) (h : ℚ) (hdet : A.det ≠ 0)
    (hcol : ∀ j, (∑ i, A i j) = if j = a then h else 0)
    (hshort : ∀ v : I → ℤ, v a = 0 →
      (∀ i, |(A *ᵥ fun j => (v j : ℚ)) i| < 1) → v = 0) :
    ∃ (d : ℕ) (S : Matrix (Fin (d+1)) (Fin (d+1)) ℚ), S.det = A.det ∧
      (∀ j, (∑ i, S i j) = if j = Fin.last d then h else 0) ∧
      (∃ L : Matrix (Fin d) (Fin (d+1)) ℚ, L * S.submatrix id Fin.castSucc = 1) ∧
      (∀ v : Fin d → ℤ, (∀ i, |(S.submatrix id Fin.castSucc *ᵥ fun j => (v j : ℚ)) i| < 1) →
        v = 0) := by
  classical
  let d := Fintype.card I - 1
  have hI : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨a⟩
  let f : I ≃ Fin (d+1) := Fintype.equivFinOfCardEq (by dsimp [d]; omega)
  let e := f.trans (Equiv.swap (f a) (Fin.last d))
  have ea : e a = Fin.last d := by simp [e]
  let S := Matrix.reindex e e A
  have hS : S.det = A.det := Matrix.det_reindex_self e A
  refine ⟨d, S, hS, ?_, ?_, ?_⟩
  · intro j
    change (∑ i, A (e.symm i) (e.symm j)) = _
    rw [e.symm.sum_comp (fun i => A i (e.symm j)), hcol]
    simp only [← ea, e.symm_apply_eq]
  · let L : Matrix (Fin d) (Fin (d+1)) ℚ := S⁻¹.submatrix Fin.castSucc id
    refine ⟨L, ?_⟩
    have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hS ▸ hdet))
    ext i j
    have H := congrFun (congrFun hinv i.castSucc) j.castSucc
    simpa [Matrix.mul_apply, Matrix.one_apply, L] using H
  · intro v hv
    let w : Fin (d+1) → ℤ := Fin.snoc v 0
    have w0 : w (Fin.last d) = 0 := Fin.snoc_last _ _
    have H : ∀ i, |(S *ᵥ fun j => (w j : ℚ)) i| < 1 := by
      intro i
      have hsum : (S *ᵥ fun j => (w j : ℚ)) i =
          (S.submatrix id Fin.castSucc *ᵥ fun j => (v j : ℚ)) i := by
        change (∑ j, S i j * (w j : ℚ)) = ∑ j : Fin d, S i j.castSucc * (v j : ℚ)
        rw [Fin.sum_univ_castSucc]; simp [w]
      rw [hsum]; exact hv i
    have hwa : (w ∘ e) a = 0 := by simp [Function.comp, ea, w0]
    have ho := hshort (w ∘ e) hwa (by
      intro i
      specialize H (e i)
      change |∑ j, A i j * (w (e j) : ℚ)| < 1
      change |∑ j, A (e.symm (e i)) (e.symm j) * (w j : ℚ)| < 1 at H
      rw [← e.sum_comp (fun j => A (e.symm (e i)) (e.symm j) * (w j : ℚ))] at H
      simpa using H)
    funext j
    have hz := congrFun ho (e.symm j.castSucc)
    simpa [Function.comp, w] using hz

end CyclicPack
