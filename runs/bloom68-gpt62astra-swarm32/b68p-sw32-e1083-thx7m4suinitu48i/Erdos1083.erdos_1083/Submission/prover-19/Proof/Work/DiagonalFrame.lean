import FormalConjecturesUtil

/-! # Frames for symmetric bilinear forms

In an orthogonal basis, the rank of a symmetric form counts the basis vectors with
nonzero self-pairing. Selecting any `m` of them gives a frame with invertible Gram matrix.
-/

namespace Erdos1083.DiagonalFrame

open Module

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]

/-- Up to the rank of a symmetric form, we can choose independent, pairwise orthogonal
vectors whose self-pairings are nonzero. -/
theorem exists_orthogonal_frame [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (hB : B.IsSymm) {m : ℕ} (hm : m ≤ finrank K (LinearMap.range B)) :
    ∃ v : Fin m → V, B.IsOrthoᵢ v ∧ (∀ i, B (v i) (v i) ≠ 0) ∧ LinearIndependent K v := by
  classical
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp hB)
  let w := fun i ↦ B (b i) (b i)
  have hdiag : LinearMap.toMatrix b b.dualBasis B = Matrix.diagonal w := by
    ext i j
    rw [LinearMap.toMatrix_apply, b.dualBasis_repr]
    obtain rfl | hij := eq_or_ne i j
    · exact (Matrix.diagonal_apply_eq w _).symm
    · rw [Matrix.diagonal_apply_ne w hij]
      exact hb hij.symm
  have hcard : Fintype.card {i // w i ≠ 0} = finrank K (LinearMap.range B) := by
    rw [← Matrix.rank_diagonal w, ← hdiag, Matrix.rank_eq_finrank_range_toLin _ b.dualBasis b,
      Matrix.toLin_toMatrix]
  obtain ⟨e⟩ : Nonempty (Fin m ↪ {i // w i ≠ 0}) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, hcard] using hm)
  let f := e.trans (Function.Embedding.subtype _)
  exact ⟨fun i ↦ b (f i), fun _ _ hij ↦ hb (f.injective.ne hij), fun i ↦ (e i).property,
    b.linearIndependent.comp f f.injective⟩

/-- Any size up to the rank of `B` is realized by an independent frame with nonzero Gram
determinant, including the empty frame when `m = 0`. -/
theorem exists_frame [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    {m : ℕ} (hm : m ≤ finrank K (LinearMap.range B)) :
    ∃ v : Fin m → V, (Matrix.of fun i j ↦ B (v i) (v j)).det ≠ 0 ∧ LinearIndependent K v := by
  obtain ⟨v, ho, hn, hv⟩ := exists_orthogonal_frame B hB hm
  have hd : (Matrix.of fun i j ↦ B (v i) (v j)).IsDiag := fun _ _ hij ↦ ho hij
  refine ⟨v, ?_, hv⟩
  rw [← hd.diagonal_diag, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hn i

/-- Apply the frame theorem to the restriction to `U`, returning vectors and linear
independence in the ambient space. Only `U` needs to be finite-dimensional. -/
theorem exists_frame_in (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (U : Submodule K V)
    [FiniteDimensional K U] {m : ℕ} (hm : m ≤ finrank K (LinearMap.range (B.restrict U))) :
    ∃ v : Fin m → V, (∀ i, v i ∈ U) ∧
      (Matrix.of fun i j ↦ B (v i) (v j)).det ≠ 0 ∧ LinearIndependent K v := by
  obtain ⟨v, hd, hv⟩ := exists_frame (B.restrict U) (hB.restrict U) hm
  exact ⟨fun i ↦ (v i : V), fun i ↦ (v i).property, hd, hv.map' U.subtype U.ker_subtype⟩

end Erdos1083.DiagonalFrame
