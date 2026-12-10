import Submission.Packing

/-! Substitution of a rational block in each output coordinate of a pack. -/
namespace DSS

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ)

/-- Group the last coordinates (the old inputs) before the internal coordinates. -/
private def splitIndex (ι : Type) : Fin (s + 1) × ι ≃ ι ⊕ (Fin s × ι) :=
  (finSuccEquivLast.prodCongr (Equiv.refl ι)).trans optionProdEquiv

private def minusSum : Matrix ι (Fin s × ι) ℚ :=
  of fun i p => if i = p.2 then -1 else 0

private lemma minusSum_mulVec (u : Fin s × ι → ℚ) (i : ι) :
    (minusSum s *ᵥ u) i = -(∑ j, u (j, i)) := by
  simp [minusSum, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

/-- In grouped coordinates the preparation is triangular: it uses `A` on the old
inputs, subtracts the sum of each internal block, and copies the internal inputs. -/
private def prepare (A : Matrix ι ι ℚ) : Matrix (Fin (s + 1) × ι) (Fin (s + 1) × ι) ℚ :=
  (fromBlocks A (minusSum s) 0 1).submatrix (splitIndex s ι) (splitIndex s ι)

private def blockInput (A : Matrix ι ι ℚ) (v : Fin (s + 1) × ι → ℚ) (i : ι)
    (j : Fin (s + 1)) : ℚ := (prepare s A *ᵥ v) (j, i)

private lemma blockInput_castSucc (A : Matrix ι ι ℚ) (v : Fin (s + 1) × ι → ℚ) (i : ι)
    (j : Fin s) : blockInput s A v i j.castSucc = v (j.castSucc, i) := by
  rw [blockInput, prepare, submatrix_mulVec_equiv, fromBlocks_mulVec]
  simp [Function.comp_def, splitIndex]

private lemma blockInput_last (A : Matrix ι ι ℚ) (v : Fin (s + 1) × ι → ℚ) (i : ι) :
    blockInput s A v i (Fin.last s) =
      (A *ᵥ fun k => v (Fin.last s, k)) i - ∑ j : Fin s, v (j.castSucc, i) := by
  rw [blockInput, prepare, submatrix_mulVec_equiv, fromBlocks_mulVec]
  simp [Function.comp_def, splitIndex, minusSum_mulVec, sub_eq_add_neg]

private lemma sum_blockInput (A : Matrix ι ι ℚ) (v : Fin (s + 1) × ι → ℚ) (i : ι) :
    ∑ j, blockInput s A v i j = (A *ᵥ fun k => v (Fin.last s, k)) i := by
  rw [Fin.sum_univ_castSucc, blockInput_last]
  simp [blockInput_castSucc]

private def substMatrix (A : Matrix ι ι ℚ) (T : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ) :
    Matrix (Fin (s + 1) × ι) (Fin (s + 1) × ι) ℚ :=
  blockDiagonal (fun _ : ι => T) * prepare s A

private lemma substMatrix_det (A : Matrix ι ι ℚ) (T : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ) :
    (substMatrix s A T).det = T.det ^ Fintype.card ι * A.det := by
  simp [substMatrix, det_mul, prepare]

private lemma substMatrix_mulVec (A : Matrix ι ι ℚ) (T : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ)
    (v : Fin (s + 1) × ι → ℚ) (j : Fin (s + 1)) (i : ι) :
    (substMatrix s A T *ᵥ v) (j, i) = (T *ᵥ blockInput s A v i) j := by
  rw [substMatrix, ← mulVec_mulVec]
  change _ = (T *ᵥ fun k => (prepare s A *ᵥ v) (k, i)) j
  generalize prepare s A *ᵥ v = w
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]

/-- Apply the guarded block `T` independently at every coordinate of `P`, using
its last input to make the block total equal to the corresponding output of `P`. -/
theorem substitute {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pack ι) (s : ℕ)
    (T : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ) (hdet : 0 < T.det)
    (htot : ∀ y : Fin (s + 1) → ℚ, ∑ j, (T *ᵥ y) j = (3/2 : ℚ) * ∑ j, y j)
    (hguard : ∀ y : Fin (s + 1) → ℚ, (∀ j : Fin s, ∃ a : ℤ, y j.castSucc = (a : ℚ)) →
      (∀ j, |(T *ᵥ y) j| < 1) → |∑ j, y j| < 1 ∧ ((∑ j, y j) = 0 → y = 0)) :
    ∃ P' : Pack (Fin (s + 1) × ι),
      P'.cost = T.det ^ Fintype.card ι / (3/2 : ℚ) * P.cost := by
  refine ⟨{
    M := substMatrix s P.M T
    p := (Fin.last s, P.p)
    mass := (3/2 : ℚ) * P.mass
    mass_pos := mul_pos (by norm_num) P.mass_pos
    det_ne := by
      rw [substMatrix_det]
      exact mul_ne_zero (pow_ne_zero _ hdet.ne') P.det_ne
    charge := ?_
    guard := ?_ }, ?_⟩
  · intro v
    rw [Fintype.sum_prod_type_right]
    simp_rw [substMatrix_mulVec, htot, sum_blockInput]
    rw [← Finset.mul_sum, P.charge, mul_assoc]
  · intro z hp hz
    let v : Fin (s + 1) × ι → ℚ := fun q => (z q : ℚ)
    let z₀ : ι → ℤ := fun i => z (Fin.last s, i)
    have hb (i : ι) := hguard (blockInput s P.M v i)
      (fun j => ⟨z (j.castSucc, i), blockInput_castSucc s P.M v i j⟩)
      (fun j => by simpa only [substMatrix_mulVec] using hz (j, i))
    -- Small block outputs give small old outputs, so the old inputs vanish.
    have hz₀ : z₀ = 0 := P.guard z₀ hp (fun i => by
      simpa only [sum_blockInput] using (hb i).1)
    -- The blocks now have total zero; the other half of the block guard kills each one.
    have hy (i : ι) : blockInput s P.M v i = 0 := by
      apply (hb i).2
      rw [sum_blockInput]
      change (P.M *ᵥ fun k => (z₀ k : ℚ)) i = 0
      simp [hz₀, mulVec, dotProduct]
    funext q
    obtain ⟨j, i⟩ := q
    change z (j, i) = 0
    cases j using Fin.lastCases with
    | last => exact congrFun hz₀ i
    | cast k => simpa [blockInput_castSucc, v] using congrFun (hy i) k.castSucc
  · change |(substMatrix s P.M T).det| / ((3/2 : ℚ) * P.mass) =
      T.det ^ Fintype.card ι / (3/2 : ℚ) * (|P.M.det| / P.mass)
    rw [substMatrix_det, abs_mul, abs_of_pos (pow_pos hdet _), mul_div_mul_comm]

end DSS
