import FormalConjecturesUtil

/-!
# Block composition of rational cube-admissible matrices

`filterLatticeStep B T s` is indexed by pairs. It applies `B` to the slice at `s`,
leaving the other slices intact. Within each resulting block it subtracts the sum
of the other coordinates from the `s` coordinate, then applies `T`. Thus the vector
fed to `T` has sum equal to the original output of `B` on that slice.

Both index types are arbitrary finite types. `scalarFilterAt_finLast` and
`filterLattice_compose` give the interface with a scalar filter on `Fin (m+1)`.
-/

namespace Erdos1

open Matrix
open scoped BigOperators

/-- The open unit cube contains no image of a nonzero integral parameter. -/
def CubeAdmissible {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℚ) : Prop :=
  ∀ z : κ → ℤ, (∀ i, |(A *ᵥ (fun j ↦ (z j : ℚ))) i| < 1) → z = 0

/-- The distinguished column has sum `H` and every other column has sum zero. -/
def LatticeColumnSums {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (A : Matrix ι κ ℚ) (d : κ) (H : ℚ) : Prop :=
  ∀ j, (∑ i, A i j) = if j = d then H else 0

/-- The scalar filter only requires integrality away from its distinguished input. -/
def ScalarFilterAt {σ : Type*} [Fintype σ] (T : Matrix σ σ ℚ) (s : σ) : Prop :=
  ∀ u : σ → ℚ, (∀ j, j ≠ s → ∃ a : ℤ, u j = (a : ℚ)) →
    (∀ i, |(T *ᵥ u) i| < 1) → |∑ i, u i| < 1 ∧ ((∑ i, u i) = 0 → u = 0)

/-- A filter stated using the first `m` coordinates is a filter at `Fin.last m`. -/
theorem scalarFilterAt_finLast {m : ℕ} {T : Matrix (Fin (m+1)) (Fin (m+1)) ℚ}
    (hf : ∀ u : Fin (m+1) → ℚ, (∀ j : Fin m, ∃ a : ℤ, u j.castSucc = (a : ℚ)) →
      (∀ i, |(T *ᵥ u) i| < 1) → |∑ i, u i| < 1 ∧ ((∑ i, u i) = 0 → u = 0)) :
    ScalarFilterAt T (Fin.last m) :=
  fun u hint ↦ hf u fun j ↦ hint j.castSucc (Fin.castSucc_ne_last j)

section Construction

variable {τ σ : Type*} [Fintype τ] [DecidableEq τ] [Fintype σ] [DecidableEq σ]

/-- All rows are unchanged except `s`, which gets coefficient `1` at `s` and `-1` elsewhere. -/
private def blockShear (s : σ) : Matrix σ σ ℚ :=
  (1 : Matrix σ σ ℚ).updateRow s (fun j ↦ if j = s then 1 else -1)

/-- Act by `B` on one slice of `τ × σ` and by the identity on the rest. -/
private def sliceLift (B : Matrix τ τ ℚ) (s : σ) : Matrix (τ × σ) (τ × σ) ℚ :=
  blockDiagonal (fun j : σ ↦ if j = s then B else 1)

/-- Apply the same matrix in every `σ`-block; `blockDiagonal` puts its block index last. -/
private def onBlocks (C : Matrix σ σ ℚ) : Matrix (τ × σ) (τ × σ) ℚ :=
  (blockDiagonal (fun _ : τ ↦ C)).submatrix (Equiv.prodComm τ σ) (Equiv.prodComm τ σ)

/-- The generic rational matrix step, with distinguished output column `(d,s)` when
`d` was the distinguished column of `B`. -/
def filterLatticeStep (B : Matrix τ τ ℚ) (T : Matrix σ σ ℚ) (s : σ) :
    Matrix (τ × σ) (τ × σ) ℚ :=
  onBlocks (T * blockShear s) * sliceLift B s

/-- The input of the scalar filter in block `i`, including the correction at `s`. -/
def filterLatticeInput (B : Matrix τ τ ℚ) (s : σ) (v : τ × σ → ℚ) (i : τ) : σ → ℚ :=
  blockShear s *ᵥ fun j ↦ (sliceLift B s *ᵥ v) (i,j)

omit [DecidableEq τ] in
private theorem blockDiagonal_action (M : σ → Matrix τ τ ℚ) (v : τ × σ → ℚ) (i : τ) (j : σ) :
    (blockDiagonal M *ᵥ v) (i,j) = (M j *ᵥ (fun k ↦ v (k,j))) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]

private theorem sliceLift_action (B : Matrix τ τ ℚ) (s : σ) (v : τ × σ → ℚ) (i : τ) (j : σ) :
    (sliceLift B s *ᵥ v) (i,j) = if j = s then (B *ᵥ (fun k ↦ v (k,s))) i else v (i,j) := by
  rw [sliceLift, blockDiagonal_action]
  by_cases h : j = s <;> simp [h]

omit [DecidableEq σ] in
private theorem onBlocks_action (C : Matrix σ σ ℚ) (v : τ × σ → ℚ) (i : τ) (j : σ) :
    (onBlocks C *ᵥ v) (i,j) = (C *ᵥ (fun b ↦ v (i,b))) j := by
  rw [onBlocks, submatrix_mulVec_equiv]
  exact blockDiagonal_action _ _ _ _

private theorem blockShear_action_ne (s : σ) (v : σ → ℚ) {j : σ} (hj : j ≠ s) :
    (blockShear s *ᵥ v) j = v j := by
  simp [blockShear, updateRow_mulVec, hj]

private theorem blockShear_action_sum (s : σ) (v : σ → ℚ) :
    (∑ j, (blockShear s *ᵥ v) j) = v s := by
  have hne (j : {j : σ // j ≠ s}) : j.val ≠ s := j.property
  rw [Fintype.sum_eq_add_sum_subtype_ne _ s]
  simp only [blockShear, updateRow_mulVec, one_mulVec, Function.update_self,
    Function.update_of_ne (hne _), dotProduct]
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ (if j = s then (1 : ℚ) else -1) * v j) s]
  simp [hne]

/-- The unrestricted `s` coordinate collects the correction; all other inputs are unchanged. -/
theorem filterLatticeInput_ne (B : Matrix τ τ ℚ) (s : σ) (v : τ × σ → ℚ) (i : τ)
    {j : σ} (hj : j ≠ s) : filterLatticeInput B s v i j = v (i,j) := by
  rw [filterLatticeInput, blockShear_action_ne _ _ hj, sliceLift_action, if_neg hj]

/-- The scalar argument extracted from block `i` is exactly the `i`th old output. -/
theorem filterLatticeInput_sum (B : Matrix τ τ ℚ) (s : σ) (v : τ × σ → ℚ) (i : τ) :
    (∑ j, filterLatticeInput B s v i j) = (B *ᵥ (fun k ↦ v (k,s))) i := by
  rw [filterLatticeInput, blockShear_action_sum, sliceLift_action, if_pos rfl]

/-- The output in block `i` is `T` applied to that block's corrected input. -/
theorem filterLatticeStep_mulVec (B : Matrix τ τ ℚ) (T : Matrix σ σ ℚ) (s : σ)
    (v : τ × σ → ℚ) (i : τ) (j : σ) :
    (filterLatticeStep B T s *ᵥ v) (i,j) = (T *ᵥ filterLatticeInput B s v i) j := by
  rw [filterLatticeStep, ← mulVec_mulVec, onBlocks_action, ← mulVec_mulVec]
  rfl

/-- A scalar filter transports cube-admissibility to the product matrix. -/
theorem filterLatticeStep_admissible (B : Matrix τ τ ℚ) (T : Matrix σ σ ℚ) (s : σ)
    (hB : CubeAdmissible B) (hf : ScalarFilterAt T s) : CubeAdmissible (filterLatticeStep B T s) := by
  intro z hz
  let v : τ × σ → ℚ := fun p ↦ (z p : ℚ)
  let u (i : τ) := filterLatticeInput B s v i
  let w : τ → ℤ := fun i ↦ z (i,s)
  have hfilter (i : τ) : |∑ j, u i j| < 1 ∧ ((∑ j, u i j) = 0 → u i = 0) := by
    apply hf
    · intro j hj
      exact ⟨z (i,j), filterLatticeInput_ne B s v i hj⟩
    · intro j
      exact (filterLatticeStep_mulVec B T s v i j) ▸ hz (i,j)
  have hw : w = 0 := hB w fun i ↦ by
    simpa only [u, filterLatticeInput_sum] using (hfilter i).1
  have hv : (fun k ↦ v (k,s)) = 0 := by
    funext k
    change (w k : ℚ) = 0
    exact_mod_cast (show w k = 0 from congrFun hw k)
  have hu (i : τ) : u i = 0 := (hfilter i).2 (by
    simp only [u, filterLatticeInput_sum, hv, mulVec_zero, Pi.zero_apply])
  funext p
  obtain ⟨i,j⟩ := p
  by_cases hj : j = s
  · subst j
    exact congrFun hw i
  · have hq : (z (i,j) : ℚ) = 0 := (filterLatticeInput_ne B s v i hj).symm.trans (congrFun (hu i) j)
    exact_mod_cast hq

private theorem sum_mulVec_by_columns {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (v : κ → ℚ) :
    (∑ i, (A *ᵥ v) i) = ∑ j, (∑ i, A i j) * v j := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_comm

/-- A formula for the sum of the entire output, before evaluating on a single column. -/
theorem filterLatticeStep_sum (B : Matrix τ τ ℚ) (T : Matrix σ σ ℚ) (d : τ) (s : σ)
    {H K : ℚ} (hB : LatticeColumnSums B d H) (hT : ∀ j, (∑ i, T i j) = K) (v : τ × σ → ℚ) :
    (∑ p, (filterLatticeStep B T s *ᵥ v) p) = (H*K) * v (d,s) := by
  calc
    _ = ∑ i, ∑ j, (T *ᵥ filterLatticeInput B s v i) j := by
      rw [Fintype.sum_prod_type]; simp only [filterLatticeStep_mulVec]
    _ = ∑ i, K * (∑ j, filterLatticeInput B s v i j) := by
      simp only [sum_mulVec_by_columns, hT, Finset.mul_sum]
    _ = K * (∑ i, (B *ᵥ (fun k ↦ v (k,s))) i) := by
      simp only [filterLatticeInput_sum, Finset.mul_sum]
    _ = _ := by
      rw [sum_mulVec_by_columns]
      have hcol (j : τ) : (∑ i, B i j) = if j = d then H else 0 := hB j
      simp only [hcol, ite_mul, zero_mul, Fintype.sum_ite_eq']
      ring

/-- The only possibly nonzero column sum is at `(d,s)`, and it is `H*K`. -/
theorem filterLatticeStep_colSums (B : Matrix τ τ ℚ) (T : Matrix σ σ ℚ) (d : τ) (s : σ)
    {H K : ℚ} (hB : LatticeColumnSums B d H) (hT : ∀ j, (∑ i, T i j) = K) :
    LatticeColumnSums (filterLatticeStep B T s) (d,s) (H*K) := by
  intro j
  have h := filterLatticeStep_sum B T d s hB hT (Pi.single j 1)
  rw [mulVec_single_one] at h
  by_cases hj : j = (d,s)
  · subst j
    simpa only [col_apply, Pi.single_eq_same, mul_one, if_true] using h
  · simpa only [col_apply, Pi.single_eq_of_ne (Ne.symm hj), mul_zero, if_neg hj] using h

/- The lift consists of one copy of `B` and identity blocks. Each remaining block
is `T` times an elementary row correction of determinant one. -/

private theorem blockShear_det (s : σ) : (blockShear s).det = 1 := by
  let c : σ → ℚ := fun j ↦ if j = s then 1 else -1
  have hc : (∑ j, c j • (1 : Matrix σ σ ℚ) j) = c := by
    funext i
    simp [Finset.sum_apply, Matrix.one_apply, mul_ite]
  calc
    _ = ((1 : Matrix σ σ ℚ).updateRow s (∑ j, c j • (1 : Matrix σ σ ℚ) j)).det := by
      rw [hc]; rfl
    _ = _ := by rw [det_updateRow_sum]; simp [c]

private theorem sliceLift_det (B : Matrix τ τ ℚ) (s : σ) : (sliceLift B s).det = B.det := by
  rw [sliceLift, det_blockDiagonal]
  have hj (j : σ) : (if j = s then B else 1).det = if j = s then B.det else 1 := by
    by_cases h : j = s <;> simp [h]
  simp [hj]

private theorem onBlocks_det (C : Matrix σ σ ℚ) :
    (onBlocks C : Matrix (τ × σ) (τ × σ) ℚ).det = C.det ^ Fintype.card τ := by
  rw [onBlocks, det_submatrix_equiv_self, det_blockDiagonal]
  simp

/-- Signed determinant formula: the shear and the simultaneous index swap introduce no sign. -/
theorem filterLatticeStep_det (B : Matrix τ τ ℚ) (T : Matrix σ σ ℚ) (s : σ) :
    (filterLatticeStep B T s).det = B.det * T.det ^ Fintype.card τ := by
  rw [filterLatticeStep, det_mul, onBlocks_det, det_mul, blockShear_det, mul_one, sliceLift_det,
    mul_comm]

/-- In the positive filter-determinant case the absolute determinant grows by `D ^ card τ`. -/
theorem filterLatticeStep_abs_det (B : Matrix τ τ ℚ) (T : Matrix σ σ ℚ) (s : σ)
    {D : ℚ} (hdetT : T.det = D) (hD : 0 < D) :
    |(filterLatticeStep B T s).det| = |B.det| * D ^ Fintype.card τ := by
  rw [filterLatticeStep_det, hdetT, abs_mul, abs_of_pos (pow_pos hD _)]

/-- All the recursion invariants for distinguished coordinates in arbitrary finite types. -/
theorem filterLattice_compose_at (B : Matrix τ τ ℚ) (T : Matrix σ σ ℚ) (d : τ) (s : σ)
    {H K D : ℚ} (hB : CubeAdmissible B) (hcolB : LatticeColumnSums B d H) (hH : 0 < H)
    (hcolT : ∀ j, (∑ i, T i j) = K) (hK : 0 < K) (hdetT : T.det = D) (hD : 0 < D)
    (hf : ScalarFilterAt T s) :
    CubeAdmissible (filterLatticeStep B T s) ∧
      LatticeColumnSums (filterLatticeStep B T s) (d,s) (H*K) ∧ 0 < H*K ∧
      |(filterLatticeStep B T s).det| = |B.det| * D ^ Fintype.card τ :=
  ⟨filterLatticeStep_admissible B T s hB hf, filterLatticeStep_colSums B T d s hcolB hcolT,
    mul_pos hH hK, filterLatticeStep_abs_det B T s hdetT hD⟩

/-- The composition theorem with the `castSucc` form of the scalar filter. In particular this
applies without modification when `m = 0`. -/
theorem filterLattice_compose {m : ℕ} (B : Matrix τ τ ℚ)
    (T : Matrix (Fin (m+1)) (Fin (m+1)) ℚ) (d : τ) {H K D : ℚ}
    (hB : CubeAdmissible B) (hcolB : LatticeColumnSums B d H) (hH : 0 < H)
    (hcolT : ∀ j, (∑ i, T i j) = K) (hK : 0 < K) (hdetT : T.det = D) (hD : 0 < D)
    (hf : ∀ u : Fin (m+1) → ℚ, (∀ j : Fin m, ∃ a : ℤ, u j.castSucc = (a : ℚ)) →
      (∀ i, |(T *ᵥ u) i| < 1) → |∑ i, u i| < 1 ∧ ((∑ i, u i) = 0 → u = 0)) :
    CubeAdmissible (filterLatticeStep B T (Fin.last m)) ∧
      LatticeColumnSums (filterLatticeStep B T (Fin.last m)) (d,Fin.last m) (H*K) ∧
      0 < H*K ∧ |(filterLatticeStep B T (Fin.last m)).det| = |B.det| * D ^ Fintype.card τ :=
  filterLattice_compose_at B T d _ hB hcolB hH hcolT hK hdetT hD (scalarFilterAt_finLast hf)

end Construction

end Erdos1
