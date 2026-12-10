import Mathlib

/-!
# A saturated affine perturbation in codimension one

For every integral full-row-rank `B` of size `d × (d+1)` we find a *fixed*
`E` and a fixed first row `r` such that adjoining `r` to `t • B + E` gives
an integral unimodular matrix for **every** integral `t`. In particular the
rows of the perturbation generate the entire integral kernel of its signed
maximal-minor vector; a mere rational-spanning assertion would not suffice.
-/

namespace Erdos1.TreeTransfer

open Matrix Module

variable {d : ℕ}

/-- The rectangular shape used throughout the transfer, with the `d` basis vectors as rows. -/
abbrev Rect (d : ℕ) (R : Type*) := Matrix (Fin d) (Fin (d+1)) R

/-- Adjoin one first row. -/
def augment {R : Type*} (r : Fin (d+1) → R) (B : Rect d R) :
    Matrix (Fin (d+1)) (Fin (d+1)) R := Matrix.of (Matrix.vecCons r B.row)

/-- The determinant left after column `j` is deleted. -/
def minor {R : Type*} [CommRing R] (B : Rect d R) (j : Fin (d+1)) : R :=
  (B.submatrix id j.succAbove).det

/-- The integral normal used as the digit row, before taking absolute values. -/
def normal (B : Rect d ℤ) (j : Fin (d+1)) : ℤ := (-1) ^ (j : ℕ) * minor B j

/-- Convert Smith's adapted bases to a perturbation in the *original* row coordinates. -/
theorem exists_primitive_perturbation (B : Rect d ℤ) (h : LinearIndependent ℤ B.row) :
    ∃ (E : Rect d ℤ) (r : Fin (d+1) → ℤ), ∀ t : ℤ, IsUnit (augment r (t • B + E)) := by
  classical
  let N := Submodule.span ℤ (Set.range B.row)
  let b : Basis (Fin d) ℤ N := Basis.span h
  obtain ⟨n, s⟩ := N.smithNormalForm (Pi.basisFun ℤ (Fin (d+1)))
  have hn : n = d := by simpa using Fintype.card_congr (s.bN.indexEquiv b)
  subst n
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Fin.castSucc s.f
    (Fin.castSucc_injective d) s.f.injective
  let v := s.bM.reindex σ.symm
  have hsv (i : Fin d) : (s.bN i : Fin (d+1) → ℤ) = s.a i • v i.castSucc := by
    simp [v, hσ, s.snf]
  let e : N →ₗ[ℤ] (Fin (d+1) → ℤ) := s.bN.constr ℤ (fun i => v i.succ)
  let E : Rect d ℤ := Matrix.of fun i => e (b i)
  refine ⟨E, v 0, fun t => ?_⟩
  let X := augment (v 0) (t • B + E)
  let S := Submodule.span ℤ (Set.range X.row)
  let φ : N →ₗ[ℤ] (Fin (d+1) → ℤ) := t • N.subtype + e
  have hrow (i : Fin d) : φ (b i) = X.row i.succ := by
    change t • (b i : Fin (d+1) → ℤ) + e (b i) = _
    rw [show (b i : Fin (d+1) → ℤ) = B.row i from Basis.coe_span_apply h i]
    rfl
  have hφ (x : N) : φ x ∈ S := by
    rw [← b.sum_repr x, map_sum]
    exact S.sum_mem fun i _ => by
      rw [map_smul, hrow]
      exact S.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
  have hv (j : Fin (d+1)) : v j ∈ S := by
    induction j using Fin.induction with
    | zero => exact Submodule.subset_span ⟨0, rfl⟩
    | succ i ih =>
      have hp := hφ (s.bN i)
      change t • (s.bN i : Fin (d+1) → ℤ) + e (s.bN i) ∈ S at hp
      rw [hsv, show e (s.bN i) = v i.succ from s.bN.constr_basis ..] at hp
      exact (S.add_mem_iff_right (S.smul_mem _ (S.smul_mem _ ih))).mp hp
  have htop : S = ⊤ := top_unique <| v.span_eq ▸ Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩; exact hv j)
  apply Matrix.vecMul_surjective_iff_isUnit.mp
  exact (LinearMap.range_eq_top.mp ((range_vecMulLinear X).trans htop))

lemma det_augment (r : Fin (d+1) → ℤ) (B : Rect d ℤ) :
    (augment r B).det = r ⬝ᵥ normal B := by
  rw [Matrix.det_succ_row_zero]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro j _
  change (-1 : ℤ)^ (j : ℕ) * r j * minor B j = r j * ((-1)^ (j : ℕ) * minor B j)
  ring

lemma mulVec_normal (B : Rect d ℤ) : B *ᵥ normal B = 0 := by
  funext i
  change B.row i ⬝ᵥ normal B = 0
  rw [← det_augment]
  exact Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Ne.symm i.succ_ne_zero) rfl

/-- Saturation: no finite-index gap between the perturbed row lattice and the normal's kernel. -/
theorem mem_rows_of_dot_normal_zero (B : Rect d ℤ) (r : Fin (d+1) → ℤ)
    (hu : IsUnit (augment r B)) (x : Fin (d+1) → ℤ) (hx : x ⬝ᵥ normal B = 0) :
    ∃ z : Fin d → ℤ, z ᵥ* B = x := by
  obtain ⟨y, rfl⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu x
  have hr : r ⬝ᵥ normal B ≠ 0 := by
    rw [← det_augment]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hy : y ᵥ* augment r B = y 0 • r + Matrix.vecTail y ᵥ* B := Matrix.vecMul_cons ..
  change (y ᵥ* augment r B) ⬝ᵥ normal B = 0 at hx
  change ∃ z, z ᵥ* B = y ᵥ* augment r B
  rw [hy, add_dotProduct, smul_dotProduct, ← Matrix.dotProduct_mulVec, mulVec_normal] at hx
  have h0 : y 0 = 0 := (mul_eq_zero.mp (by simpa using hx) : y 0 = 0 ∨ r ⬝ᵥ normal B = 0).resolve_right hr
  exact ⟨Matrix.vecTail y, by simp [hy, h0]⟩

end Erdos1.TreeTransfer
