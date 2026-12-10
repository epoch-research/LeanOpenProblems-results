import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RootPow571.Algebra
/-- A full row rank matrix admits a square column minor over any field. -/
theorem selectPivot {K : Type} [Field K] {m : ℕ} {I : Type} [Fintype I]
    (A : Matrix (Fin m) I K) (h : Function.Surjective A.mulVec) :
    ∃ j : Fin m ↪ I, (A.submatrix id j).det ≠ 0 := by
  classical
  have hfull : Submodule.span K (Set.range A.col) = ⊤ :=
    A.range_mulVecLin.symm.trans (LinearMap.range_eq_top.mpr h)
  obtain ⟨J, hj, hm⟩ := exists_maximal_linearIndepOn K A.col
  have hs : ⊤ ≤ Submodule.span K (Set.range (fun i : J ↦ A.col i)) := by
    rw [← hfull]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ J
    · exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    · obtain ⟨c, hc, hci⟩ := hm i hi
      rw [Set.image_eq_range] at hci
      simpa [smul_smul, hc] using (Submodule.smul_mem _ c⁻¹ hci)
  let b := Module.Basis.mk hj hs
  have hcard : Fintype.card J = m := by simpa using (Module.finrank_eq_card_basis b).symm
  let e : Fin m ≃ J := (Fintype.equivFinOfCardEq hcard).symm
  let j := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ J))
  refine ⟨j, ?_⟩
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_cols_iff_isUnit.mp
  exact (show LinearIndependent K (fun i : J ↦ A.col i) from hj).comp e e.injective

end RootPow571.Algebra
