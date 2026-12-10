import FormalConjecturesUtil

/-! # Square slices of a generic split-orthogonal projection -/

noncomputable section
namespace Erdos1083.TangentSlices

open Module Matrix
open scoped Matrix

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {d j m : ℕ}

/-- The exact generic frame property needed from the Cayley no-small-center lemma
`CayleyTangent.NoSmallCenter.eq_zero_of_collision`. -/
def CollisionTest (K : Type*) [Field K] [Algebra K F] (U : Matrix (Fin d) (Fin d) F) : Prop :=
  ∀ m (M N : Matrix (Fin d) (Fin m) K),
    (m < d ∨ m = d ∧ ∃ v, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≠ (N *ᵥ v) ⬝ᵥ (N *ᵥ v)) →
    ∀ c : Fin m → F, U *ᵥ (M.map (algebraMap K F) *ᵥ c) = N.map (algebraMap K F) *ᵥ c →
    M.map (algebraMap K F) *ᵥ c = 0 ∧ N.map (algebraMap K F) *ᵥ c = 0

def projection (U : Matrix (Fin d) (Fin d) F) (M N : Matrix (Fin d) (Fin j) K) :
    Matrix (Fin d) (Fin j) F := N.map (algebraMap K F) - U * M.map (algebraMap K F)

variable {U : Matrix (Fin d) (Fin d) F} {M N : Matrix (Fin d) (Fin j) K}

theorem projection_submatrix (e : Fin m → Fin j) :
    (projection U M N).submatrix id e = projection U (M.submatrix id e) (N.submatrix id e) := by
  ext a b
  simp only [projection, submatrix_apply, Matrix.sub_apply, map_apply, id_eq, mul_apply]

/-- If the full paired tangent has independent columns, all small column slices
retain their rank under projection, as does every non-null square slice. -/
theorem slice_le (hU : CollisionTest K U)
    (hj : LinearIndependent F (fromRows (M.map (algebraMap K F)) (N.map (algebraMap K F))).col)
    (e : Fin m ↪ Fin j)
    (hg : m < d ∨ m = d ∧ ∃ v,
      (M.submatrix id e *ᵥ v) ⬝ᵥ (M.submatrix id e *ᵥ v) ≠
      (N.submatrix id e *ᵥ v) ⬝ᵥ (N.submatrix id e *ᵥ v)) :
    m ≤ (projection U M N).rank := by
  let P := M.submatrix id e
  let Q := N.submatrix id e
  let μ := algebraMap K F
  let S := fromRows (P.map μ) (Q.map μ)
  have hs : LinearIndependent F S.col := by
    convert hj.comp e e.injective using 1
    funext i t
    rcases t with a|a <;> rfl
  have hsi : Function.Injective S.mulVec := Matrix.mulVec_injective_iff.mpr hs
  have hker : (projection U P Q).mulVecLin.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    change (Q.map μ - U * P.map μ) *ᵥ c = 0 at hc
    rw [sub_mulVec, ← mulVec_mulVec, sub_eq_zero] at hc
    obtain ⟨h1,h2⟩ := hU m P Q hg c hc.symm
    apply hsi
    change P.map μ *ᵥ c = 0 at h1
    change Q.map μ *ᵥ c = 0 at h2
    rw [show S *ᵥ c = Sum.elim (P.map μ *ᵥ c) (Q.map μ *ᵥ c) from fromRows_mulVec _ _ _, h1, h2, mulVec_zero]
    funext t; cases t <;> rfl
  calc
    m = (projection U P Q).rank := by
      rw [rank, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)]; simp
    _ = ((projection U M N).submatrix id e).rank := by rw [projection_submatrix]
    _ ≤ _ := Matrix.rank_submatrix_le _ _ _

/-- A genuine rank loss on an `m≥d−1` tangent can cost at most one visible coordinate. -/
theorem pred_le (hd : 0 < d) (hjd : d-1 ≤ j) (hU : CollisionTest K U)
    (hj : LinearIndependent F (fromRows (M.map (algebraMap K F)) (N.map (algebraMap K F))).col) :
    d - 1 ≤ (projection U M N).rank :=
  slice_le hU hj (Fin.castLEEmb hjd) (Or.inl (by omega))

/-- Polarization of the zero quadratic pullback over any characteristic-zero field. -/
theorem col_products [CharZero K] {P Q : Matrix (Fin d) (Fin m) K}
    (h : ∀ v, (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v)) (i j : Fin m) :
    P.col i ⬝ᵥ P.col j = Q.col i ⬝ᵥ Q.col j := by
  have h1 := h (Pi.single i 1)
  have h2 := h (Pi.single j 1)
  have h3 := h (Pi.single i 1 + Pi.single j 1)
  simp only [mulVec_add, mulVec_single, MulOpposite.op_one, one_smul,
    dotProduct_add, add_dotProduct] at h1 h2 h3
  rw [dotProduct_comm (P.col j) (P.col i), dotProduct_comm (Q.col j) (Q.col i)] at h3
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (2 : K) * (P.col i ⬝ᵥ P.col j - Q.col i ⬝ᵥ Q.col j) = 0 by
    linear_combination h3 - h1 - h2)).resolve_left (by norm_num)

/-- If the projected rank drops below `d`, then the pullbacks of the source
and target forms agree on the *entire* constant tangent, not only on a slice.
Indeed every pair of intrinsic indices lies in a `d`-element index set. -/
theorem gram_of_defect [CharZero K] (hd : 2 ≤ d) (hjd : d ≤ j) (hU : CollisionTest K U)
    (hj : LinearIndependent F (fromRows (M.map (algebraMap K F)) (N.map (algebraMap K F))).col)
    (hlt : (projection U M N).rank < d) : Mᵀ * M = Nᵀ * N := by
  classical
  ext a b
  obtain ⟨s, hs, _, hds⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ ({a,b} : Finset (Fin j)))
    ((Finset.card_insert_le _ _).trans (by simpa using hd)) (by simpa using hjd)
  let e := (s.equivFinOfCardEq hds).symm
  let f : Fin d ↪ Fin j := e.toEmbedding.trans (Function.Embedding.subtype _)
  let a' : s := ⟨a, hs (by simp)⟩
  let b' : s := ⟨b, hs (by simp)⟩
  have hsq (v : Fin d → K) : (M.submatrix id f *ᵥ v) ⬝ᵥ (M.submatrix id f *ᵥ v) =
      (N.submatrix id f *ᵥ v) ⬝ᵥ (N.submatrix id f *ᵥ v) := by
    by_contra hn; exact hlt.not_ge (slice_le hU hj f (Or.inr ⟨rfl, v, hn⟩))
  have h := col_products hsq (e.symm a') (e.symm b')
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, dotProduct,
    Matrix.submatrix_apply, id_eq, f, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Function.Embedding.subtype_apply, Equiv.apply_symm_apply, a', b'] using h

/-- A split-totally-null tangent has dimension at most `d`, including over a
field with isotropic vectors of nonzero coordinates. -/
theorem le_of_gram (hj : LinearIndependent F (fromRows (M.map (algebraMap K F)) (N.map (algebraMap K F))).col)
    (h : Mᵀ * M = Nᵀ * N) : j ≤ d := by
  let A := M.map (algebraMap K F)
  let B := N.map (algebraMap K F)
  have he : Aᵀ * A = Bᵀ * B := by
    simpa only [Matrix.map_mul, Matrix.transpose_map] using congrArg (fun T => Matrix.map T (algebraMap K F)) h
  have h₁ : Function.Injective (fromRows A B).mulVec := Matrix.mulVec_injective_iff.mpr hj
  have h₂ : Function.Injective (fromRows A (-B)).mulVec := by
    intro u v huv
    rw [fromRows_mulVec, fromRows_mulVec, neg_mulVec, neg_mulVec] at huv
    apply h₁
    rw [fromRows_mulVec, fromRows_mulVec]
    funext t
    rcases t with i|i
    · exact congrFun huv (.inl i)
    · exact neg_injective (congrFun huv (.inr i))
  have hz : (fromRows A (-B))ᵀ * fromRows A B = 0 := by
    rw [transpose_fromRows, fromCols_mul_fromRows, transpose_neg, Matrix.neg_mul, he, add_neg_cancel]
  have hdim := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  have hr (B' : Matrix (Fin d ⊕ Fin d) (Fin j) F) (hb : Function.Injective B'.mulVec) : B'.rank = j := by
    rw [rank, LinearMap.finrank_range_of_inj (f := B'.mulVecLin) hb]; simp
  rw [rank_transpose, hr _ h₂, hr _ h₁, Fintype.card_sum, Fintype.card_fin] at hdim
  omega

end Erdos1083.TangentSlices
