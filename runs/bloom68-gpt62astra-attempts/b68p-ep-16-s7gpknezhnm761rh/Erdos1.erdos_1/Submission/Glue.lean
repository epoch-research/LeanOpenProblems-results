import Submission.AuxDefs

/-! Glue a copy of a pivoted block onto each coordinate of a cube-cutting matrix. -/

namespace DSS

open Matrix
open scoped Kronecker

variable {ι κ : Type}

/-- Take the sum in each `κ`-block. -/
private def blockSum (ι κ : Type) [DecidableEq ι] : Matrix ι (ι × κ) ℚ :=
  of fun j a ↦ (1 : Matrix ι ι ℚ) j a.1

/-- Inject one value per block, at its pivot. -/
private def pivotIn (ι : Type) [DecidableEq ι] [DecidableEq κ] (p : κ) :
    Matrix (ι × κ) ι ℚ :=
  of fun a j ↦ (1 : Matrix (ι × κ) (ι × κ) ℚ) a (j, p)

private theorem blockSum_mulVec [Fintype ι] [Fintype κ] [DecidableEq ι]
    (x : ι × κ → ℚ) (j : ι) :
    (blockSum ι κ *ᵥ x) j = ∑ i, x (j, i) := by
  simp [blockSum, mulVec, dotProduct, Fintype.sum_prod_type_right, one_apply, ite_mul]

private theorem pivotIn_mulVec [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (p : κ) (v : ι → ℚ) (j : ι) (i : κ) :
    (pivotIn ι p *ᵥ v) (j, i) = if i = p then v j else 0 := by
  by_cases h : i = p <;> simp [pivotIn, mulVec, dotProduct, one_apply, ite_mul, h]

/-- `1 ⊗ₖ Q` applies `Q` independently on every block. -/
private theorem blockAction_mulVec [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Q : Matrix κ κ ℚ) (x : ι × κ → ℚ) (j : ι) (i : κ) :
    (((1 : Matrix ι ι ℚ) ⊗ₖ Q) *ᵥ x) (j, i) = (Q *ᵥ fun k ↦ x (j, k)) i := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type_right, one_apply, ite_mul]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem blockSum_pivotIn (p : κ) : blockSum ι κ * pivotIn ι p = 1 := by
  ext j k
  simp [mul_apply, pivotIn, blockSum, one_apply, mul_ite]

/-- Correct only the pivot, so that the new vector of block sums is `B` times the old one. -/
private def pivotReplace (p : κ) (B : Matrix ι ι ℚ) : Matrix (ι × κ) (ι × κ) ℚ :=
  1 + pivotIn ι p * ((B - 1) * blockSum ι κ)

private theorem pivotReplace_mulVec (p : κ) (B : Matrix ι ι ℚ) (x : ι × κ → ℚ)
    (j : ι) (i : κ) :
    (pivotReplace p B *ᵥ x) (j, i) = x (j, i) +
      if i = p then ((B - 1) *ᵥ (blockSum ι κ *ᵥ x)) j else 0 := by
  simp only [pivotReplace, add_mulVec, one_mulVec, ← mulVec_mulVec, Pi.add_apply, pivotIn_mulVec]

private theorem blockSum_pivotReplace (p : κ) (B : Matrix ι ι ℚ) :
    blockSum ι κ * pivotReplace p B = B * blockSum ι κ := by
  rw [pivotReplace, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, blockSum_pivotIn,
    Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul]
  abel

private theorem pivotReplace_sum (p : κ) (B : Matrix ι ι ℚ) (x : ι × κ → ℚ) (j : ι) :
    ∑ i, (pivotReplace p B *ᵥ x) (j, i) = (B *ᵥ (blockSum ι κ *ᵥ x)) j := by
  rw [← blockSum_mulVec (pivotReplace p B *ᵥ x) j, mulVec_mulVec, blockSum_pivotReplace,
    ← mulVec_mulVec]

private theorem pivotReplace_det (p : κ) (B : Matrix ι ι ℚ) :
    (pivotReplace p B).det = B.det := by
  rw [pivotReplace, det_one_add_mul_comm, Matrix.mul_assoc, blockSum_pivotIn, Matrix.mul_one]
  congr 1
  abel

private def gluedMatrix (p : κ) (B : Matrix ι ι ℚ) (Q : Matrix κ κ ℚ) :=
  ((1 : Matrix ι ι ℚ) ⊗ₖ Q) * pivotReplace p B

private theorem gluedMatrix_det (p : κ) (B : Matrix ι ι ℚ) (Q : Matrix κ κ ℚ) :
    (gluedMatrix p B Q).det = Q.det ^ Fintype.card ι * B.det := by
  simp [gluedMatrix, det_mul, det_kronecker, pivotReplace_det]

private theorem gluedMatrix_mulVec (p : κ) (B : Matrix ι ι ℚ) (Q : Matrix κ κ ℚ)
    (x : ι × κ → ℚ) (j : ι) (i : κ) :
    (gluedMatrix p B Q *ᵥ x) (j, i) = (Q *ᵥ fun k ↦ (pivotReplace p B *ᵥ x) (j, k)) i := by
  rw [gluedMatrix, ← mulVec_mulVec, blockAction_mulVec]

omit [DecidableEq ι] in
private theorem colSum_action {B : Matrix ι ι ℚ} {s : ℚ} (hc : ColSum B s) (x : ι → ℚ) :
    ∑ i, (B *ᵥ x) i = s * ∑ i, x i := by
  change (∑ i, ∑ j, B i j * x j) = _
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hc j]

private theorem gluedMatrix_colSum (p : κ) {B : Matrix ι ι ℚ} {Q : Matrix κ κ ℚ}
    {s t : ℚ} (hc : ColSum B s) (hq : ColSum Q t) : ColSum (gluedMatrix p B Q) (t * s) := by
  have hsum (x : ι × κ → ℚ) : ∑ a, (gluedMatrix p B Q *ᵥ x) a = (t * s) * ∑ a, x a := by
    rw [Fintype.sum_prod_type]
    simp_rw [gluedMatrix_mulVec, colSum_action hq, pivotReplace_sum]
    rw [← Finset.mul_sum, colSum_action hc, mul_assoc, Fintype.sum_prod_type x]
    simp_rw [blockSum_mulVec]
  intro a
  simpa [mulVec_single_one, -mulVec_single, Pi.single_apply] using hsum (Pi.single a 1)

private theorem gluedMatrix_cutsCube (p : κ) {B : Matrix ι ι ℚ} {Q : Matrix κ κ ℚ}
    (hb : CutsCube B) (hblock : BlockTest Q p) : CutsCube (gluedMatrix p B Q) := by
  intro x hx hxsmall
  let v : ι × κ → ℚ := fun a ↦ x a
  let z : ι → ℤ := fun j ↦ ∑ i, x (j, i)
  let u : ι → κ → ℚ := fun j i ↦ (pivotReplace p B *ᵥ v) (j, i)
  have hSv : blockSum ι κ *ᵥ v = fun j ↦ (z j : ℚ) := by
    funext j
    simp [blockSum_mulVec, z, v]
  have hsum (j : ι) : ∑ i, u j i = (B *ᵥ fun k ↦ (z k : ℚ)) j := by
    dsimp only [u]
    rw [pivotReplace_sum, hSv]
  have htest (j : ι) : |∑ i, u j i| < 1 ∧ ((∑ i, u j i) = 0 → u j = 0) := by
    apply hblock
    · intro i hi
      refine ⟨x (j, i), ?_⟩
      simp [u, pivotReplace_mulVec, hi, v]
    · intro i
      simpa only [gluedMatrix_mulVec] using hxsmall (j, i)
  -- The block tests put `B z` in the open cube. Since `z` has total sum zero, it vanishes.
  have hz : z = 0 := hb z (by simpa only [Fintype.sum_prod_type, z] using hx) (fun j ↦ by
    rw [← hsum j]
    exact (htest j).1)
  have hcast : (fun k ↦ (z k : ℚ)) = (0 : ι → ℚ) := by
    funext k
    simp [hz]
  have hu0 (j : ι) : u j = 0 := (htest j).2 (by rw [hsum, hcast, mulVec_zero, Pi.zero_apply])
  -- With zero input block sums the pivot correction is also zero, so `u` recovers `x`.
  funext ⟨j, i⟩
  have h := congrFun (hu0 j) i
  change (pivotReplace p B *ᵥ v) (j, i) = 0 at h
  rw [pivotReplace_mulVec, hSv, hcast] at h
  simpa [v] using h

/-- Glue a pivoted block to a cube-cutting matrix, multiplying the column sums and
contributing one copy of the block determinant per original coordinate. -/
theorem glue {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : κ) {B : Matrix ι ι ℚ} {Q : Matrix κ κ ℚ} {s t : ℚ}
    (hc : ColSum B s) (hb : CutsCube B) (hq : ColSum Q t) (hblock : BlockTest Q p) :
    ∃ B' : Matrix (ι × κ) (ι × κ) ℚ, ColSum B' (t * s) ∧ CutsCube B' ∧
      B'.det = Q.det ^ Fintype.card ι * B.det :=
  ⟨gluedMatrix p B Q, gluedMatrix_colSum p hc hq, gluedMatrix_cutsCube p hb hblock,
    gluedMatrix_det p B Q⟩

end DSS
