import Submission.Lower.Base
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A polynomial chart solving the pivot coefficients using one reciprocal determinant. -/

namespace RootPow571.GridAux
open scoped Classical Matrix
noncomputable section

variable {E M : Type}

/-- The columns not selected as pivots. -/
abbrev Free (j : E ↪ M) := {m : M // m ∉ Set.range j}

/-- Partition all columns into pivot and free columns, indexed without repetitions. -/
def splitCols (j : E ↪ M) : E ⊕ Free j ≃ M :=
  (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range j))

variable [Fintype E] [Fintype M]

theorem card_splitCols (j : E ↪ M) [Fintype (Free j)] :
    Fintype.card E + Fintype.card (Free j) = Fintype.card M := by
  simpa using Fintype.card_congr (splitCols j)

/-- Recover the remaining coefficients with the adjugate. `u` is the variable for the
inverse determinant, so the expression itself only uses ring operations. -/
def fill {R : Type} [CommRing R] (j : E ↪ M) (A : Matrix E M R)
    (b : E → R) (w : Free j → R) (u : R) (m : M) : R :=
  let L := A.submatrix id j
  let T := A.submatrix id (Subtype.val : Free j → M)
  Sum.elim (fun i ↦ u * (L.adjugate *ᵥ (b - T *ᵥ w)) i) w ((splitCols j).symm m)

/-- In particular evaluating polynomial chart inputs specializes `fill` entrywise. -/
theorem map_fill {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (j : E ↪ M) (A : Matrix E M R) (b : E → R) (w : Free j → R) (u : R) (m : M) :
    φ (fill j A b w u m) = fill j (A.map φ) (φ ∘ b) (φ ∘ w) (φ u) m := by
  obtain ⟨v,rfl⟩ := (splitCols j).surjective m
  cases v with
  | inr f => simp [fill]
  | inl i =>
    simp only [fill, Equiv.symm_apply_apply, Sum.elim_inl, map_mul, RingHom.map_mulVec]
    let L := A.submatrix id j
    let T := A.submatrix id (Subtype.val : Free j → M)
    have hL : L.adjugate.map φ = (L.map φ).adjugate := φ.map_adjugate L
    have hT : φ ∘ (b - T *ᵥ w) = (φ ∘ b) - T.map φ *ᵥ (φ ∘ w) := by
      funext e
      simp only [Function.comp_apply, Pi.sub_apply, map_sub, RingHom.map_mulVec]
    change φ u * (L.adjugate.map φ *ᵥ (φ ∘ (b - T *ᵥ w))) i = _
    rw [hL, hT]
    rfl

theorem fill_eq {K : Type} [Field K] (j : E ↪ M) (A : Matrix E M K)
    (b : E → K) (c : M → K) (h : A *ᵥ c = b) (hj : (A.submatrix id j).det ≠ 0) :
    fill j A b (fun f ↦ c f.1) (A.submatrix id j).det⁻¹ = c := by
  let L := A.submatrix id j
  let T := A.submatrix id (Subtype.val : Free j → M)
  let w : Free j → K := fun f ↦ c f.1
  have hb : b - T *ᵥ w = L *ᵥ (c ∘ j) := by
    funext e
    apply sub_eq_iff_eq_add.mpr
    rw [← h]
    change ∑ m, A e m * c m = _
    rw [← (splitCols j).sum_comp (fun m ↦ A e m * c m), Fintype.sum_sum_type]
    rfl
  funext m
  obtain ⟨v,rfl⟩ := (splitCols j).surjective m
  cases v with
  | inr f => simp [fill, splitCols]
  | inl i =>
    simp only [fill, Equiv.symm_apply_apply, Sum.elim_inl]
    change L.det⁻¹ * (L.adjugate *ᵥ (b - T *ᵥ w)) i = c (j i)
    rw [hb, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [Pi.smul_apply, smul_eq_mul, show L.det ≠ 0 from hj]

end
end RootPow571.GridAux
