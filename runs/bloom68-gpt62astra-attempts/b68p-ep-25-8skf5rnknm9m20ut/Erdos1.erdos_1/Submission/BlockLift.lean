import Submission.LatticeDefs

/-! Lifting a cube-admissible matrix by applying the same filter to each block. -/

namespace Erdos1.Construction

open Matrix

-- The second coordinate labels the block, the first the position within it.
private abbrev Coord (m r : ℕ) := Fin (r + 1) × Fin m

private def blockSums (m r : ℕ) : Matrix (Fin m) (Coord m r) ℚ :=
  of fun i p => if i = p.2 then 1 else 0

private def headRows {m : ℕ} (r : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) :
    Matrix (Coord m r) (Fin m) ℚ :=
  of fun p k => if p.1 = 0 then A p.2 k else 0

/-- Add `(B - 1)` times the vector of block sums to the heads only. -/
private def pre {m : ℕ} (r : ℕ) (B : Matrix (Fin m) (Fin m) ℚ) :
    Matrix (Coord m r) (Coord m r) ℚ :=
  1 + headRows r (B - 1) * blockSums m r

variable {m r : ℕ}

private theorem blockSums_mulVec (z : Coord m r → ℚ) (i : Fin m) :
    (blockSums m r *ᵥ z) i = ∑ j, z (j, i) := by
  simp [blockSums, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

private theorem blockSums_headRows (r : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) :
    blockSums m r * headRows r A = A := by
  ext i k
  simp [blockSums, headRows, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]

private theorem blockSums_pre (r : ℕ) (B : Matrix (Fin m) (Fin m) ℚ) :
    blockSums m r * pre r B = B * blockSums m r := by
  rw [pre, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, blockSums_headRows,
    Matrix.sub_mul, Matrix.one_mul]
  abel

private theorem pre_mulVec_tail (B : Matrix (Fin m) (Fin m) ℚ) (z : Coord m r → ℚ)
    (j : Fin r) (i : Fin m) : (pre r B *ᵥ z) (j.succ, i) = z (j.succ, i) := by
  rw [pre, add_mulVec, one_mulVec]
  simp [headRows, mulVec, dotProduct, Matrix.mul_apply]

private theorem pre_det (r : ℕ) (B : Matrix (Fin m) (Fin m) ℚ) :
    (pre r B).det = B.det := by
  rw [pre, det_one_add_mul_comm, blockSums_headRows]
  congr 1
  abel

private theorem filter_mulVec (F : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ)
    (z : Coord m r → ℚ) (j : Fin (r + 1)) (i : Fin m) :
    (blockDiagonal (fun _ : Fin m => F) *ᵥ z) (j, i) = (F *ᵥ fun k => z (k, i)) j := by
  simp [mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, ite_mul]

private theorem pre_colSum (r : ℕ) {B : Matrix (Fin m) (Fin m) ℚ} {c : ℚ} (h : ColSum B c) :
    ColSum (pre r B) c := by
  rintro ⟨j, i⟩
  have hcol (k : Fin m) : (∑ l, pre r B (l, k) (j, i)) = B k i := by
    simpa [Matrix.mul_apply, blockSums, Fintype.sum_prod_type, ite_mul, mul_ite] using
      congrArg (fun A : Matrix (Fin m) (Coord m r) ℚ => A k (j, i)) (blockSums_pre r B)
  rw [Fintype.sum_prod_type_right]
  simpa only [hcol] using h i

private theorem filter_colSum (m : ℕ) {F : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ} {b : ℚ}
    (h : ColSum F b) : ColSum (blockDiagonal (fun _ : Fin m => F)) b := by
  rintro ⟨j, i⟩
  simpa [blockDiagonal_apply, Fintype.sum_prod_type] using h j

private theorem colSum_mul {ι : Type*} [Fintype ι] {A C : Matrix ι ι ℚ} {b c : ℚ}
    (hA : ColSum A b) (hC : ColSum C c) : ColSum (A * C) (b * c) := by
  intro j
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hA _]
  rw [← Finset.mul_sum, hC j]

private theorem cubeOK_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {A : Matrix ι ι ℚ} (hA : CubeOK A) : CubeOK (reindex e e A) := by
  intro z hz
  have h₀ : z ∘ e = 0 := hA _ fun i => by
    simpa only [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_def,
      Equiv.symm_apply_apply] using hz (e i)
  funext j
  simpa using congrFun h₀ (e.symm j)

private theorem colSum_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {A : Matrix ι ι ℚ} {c : ℚ} (hA : ColSum A c) : ColSum (reindex e e A) c := by
  intro j
  exact (e.symm.sum_comp (fun i => A i (e.symm j))).trans (hA _)

/-- Apply a block filter with integral tails to lift a cube-admissible matrix from
`m` coordinates to `m * (r + 1)`, multiplying its column sum and determinant as shown. -/
theorem blockLift {m r : ℕ} {b c : ℚ}
    (B : Matrix (Fin m) (Fin m) ℚ) (hB : CubeOK B) (hBc : ColSum B c)
    (F : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) (hFb : ColSum F b)
    (hf : ∀ v : Fin (r + 1) → ℚ, (∀ j : Fin r, ∃ z : ℤ, v j.succ = (z : ℚ)) →
      (∀ i, |(F *ᵥ v) i| < 1) → |∑ j, v j| < 1 ∧ ((∑ j, v j) = 0 → v = 0)) :
    ∃ D : Matrix (Fin (m * (r + 1))) (Fin (m * (r + 1))) ℚ,
      CubeOK D ∧ ColSum D (b * c) ∧ D.det = F.det ^ m * B.det := by
  let G := blockDiagonal (fun _ : Fin m => F)
  let e : Coord m r ≃ Fin (m * (r + 1)) := (Equiv.prodComm _ _).trans finProdFinEquiv
  refine ⟨reindex e e (G * pre r B), cubeOK_reindex e ?_, colSum_reindex e ?_, ?_⟩
  · intro z hz
    let w : Coord m r → ℚ := fun p => (z p : ℚ)
    let Z : Fin m → ℤ := fun i => ∑ j : Fin (r + 1), z (j, i)
    let v := pre r B *ᵥ w
    have hcast : blockSums m r *ᵥ w = fun k => (Z k : ℚ) := by
      funext k
      simp [blockSums_mulVec, Z, w]
    have hsum (i : Fin m) : (∑ j, v (j, i)) = (B *ᵥ fun k => (Z k : ℚ)) i := by
      rw [← blockSums_mulVec]
      dsimp only [v]
      rw [mulVec_mulVec, blockSums_pre, ← mulVec_mulVec, hcast]
    have hv (i : Fin m) : |∑ j, v (j, i)| < 1 ∧
        ((∑ j, v (j, i)) = 0 → (fun j => v (j, i)) = 0) :=
      hf (fun j => v (j, i)) (fun j => ⟨z (j.succ, i), pre_mulVec_tail B w j i⟩) fun j => by
        simpa only [G, ← mulVec_mulVec, filter_mulVec, v, w] using hz (j, i)
    have hZ : Z = 0 := hB Z fun i => by rw [← hsum]; exact (hv i).1
    -- With zero block sums the head correction vanishes, so `v` is the input.
    have hcast0 : (fun k => (Z k : ℚ)) = 0 := by
      funext k
      simp [hZ]
    have hvw : v = w := by
      dsimp only [v]
      rw [pre, add_mulVec, one_mulVec, ← mulVec_mulVec, hcast, hcast0, mulVec_zero, add_zero]
    funext ⟨j, i⟩
    have he := (hv i).2 (by rw [hsum, hcast0, mulVec_zero]; rfl)
    simpa [hvw, w] using congrFun he j
  · exact colSum_mul (filter_colSum m hFb) (pre_colSum r hBc)
  · rw [det_reindex_self, det_mul, pre_det]
    simp [G, det_blockDiagonal]

end Erdos1.Construction
