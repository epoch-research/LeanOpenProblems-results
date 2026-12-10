import Submission.Framework

/-! # Substitution of guarded blocks

The head coordinates of the new input form one input to the old frame.  After
applying the old matrix there, we shear each block so that its sum is its head
and its other coordinates are unchanged.  Only then do we apply the cyclic blocks.
-/

namespace Guarded

open Matrix

private theorem block_mulVec_at {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (A : ι → Matrix α α ℚ) (v : α × ι → ℚ) (i : α) (j : ι) :
    (blockDiagonal A *ᵥ v) (i, j) = (A j *ᵥ fun l => v (l, j)) i := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]

/-- Subtract every tail coordinate from the head. -/
private def shear (r : ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) ℚ :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then -1 else 0

private theorem shear_det (r : ℕ) : (shear r).det = 1 := by
  have hu : (shear r).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    have hi : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hji)
    simp [shear, ne_of_gt hji, hi]
  rw [det_of_isUpperTriangular hu]
  simp [shear]

private theorem shear_tail {r : ℕ} (v : Fin (r+1) → ℚ) (i : Fin (r+1)) (hi : i ≠ 0) :
    (shear r *ᵥ v) i = v i := by
  simp [shear, mulVec, dotProduct, hi, ite_mul]

private theorem shear_sum {r : ℕ} (v : Fin (r+1) → ℚ) :
    ∑ i, (shear r *ᵥ v) i = v 0 := by
  rw [Fin.sum_univ_succ]
  simp_rw [shear_tail v _ (Fin.succ_ne_zero _)]
  simp [shear, mulVec, dotProduct, Fin.sum_univ_succ, fun i : Fin r => (Fin.succ_ne_zero i).symm,
    Finset.sum_neg_distrib, add_assoc]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the swapped product order this is just `diag(M,1,…,1)`. -/
private def onHeads (r : ℕ) (M : Matrix ι ι ℚ) :
    Matrix (Fin (r+1) × ι) (Fin (r+1) × ι) ℚ :=
  (blockDiagonal fun i : Fin (r+1) => if i = 0 then M else 1).submatrix
    (Equiv.prodComm _ _) (Equiv.prodComm _ _)

private theorem onHeads_det (r : ℕ) (M : Matrix ι ι ℚ) : (onHeads r M).det = M.det := by
  rw [onHeads, det_submatrix_equiv_self, det_blockDiagonal, Fin.prod_univ_succ]
  simp

private theorem onHeads_mulVec (r : ℕ) (M : Matrix ι ι ℚ) (v : Fin (r+1) × ι → ℚ)
    (i : Fin (r+1)) (j : ι) :
    (onHeads r M *ᵥ v) (i, j) =
      ((if i = 0 then M else 1) *ᵥ fun l => v (i, l)) j := by
  rw [onHeads, submatrix_mulVec_equiv]
  apply block_mulVec_at

private def frameStep (k : ℕ) (M : Matrix ι ι ℚ) :
    Matrix (Fin (2*k+3) × ι) (Fin (2*k+3) × ι) ℚ :=
  blockDiagonal (fun _ : ι => cycleMat k * shear (2*k+2)) * onHeads (2*k+2) M

private theorem frameStep_det (k : ℕ) (M : Matrix ι ι ℚ) :
    (frameStep k M).det = (cycleMat k).det ^ Fintype.card ι * M.det := by
  simp [frameStep, det_mul, det_blockDiagonal, shear_det, onHeads_det]

/-- The input to the `j`-th cyclic block. -/
private def blockInput (k : ℕ) (M : Matrix ι ι ℚ) (v : Fin (2*k+3) × ι → ℚ) (j : ι) :
    Fin (2*k+3) → ℚ :=
  shear (2*k+2) *ᵥ fun i => (onHeads (2*k+2) M *ᵥ v) (i, j)

private theorem frameStep_mulVec (k : ℕ) (M : Matrix ι ι ℚ) (v : Fin (2*k+3) × ι → ℚ)
    (i : Fin (2*k+3)) (j : ι) :
    (frameStep k M *ᵥ v) (i, j) = (cycleMat k *ᵥ blockInput k M v j) i := by
  rw [frameStep, ← mulVec_mulVec, block_mulVec_at, ← mulVec_mulVec]
  rfl

private theorem blockInput_tail (k : ℕ) (M : Matrix ι ι ℚ) (v : Fin (2*k+3) × ι → ℚ)
    (j : ι) (i : Fin (2*k+3)) (hi : i ≠ 0) : blockInput k M v j i = v (i, j) := by
  rw [blockInput, shear_tail _ i hi, onHeads_mulVec, if_neg hi, one_mulVec]

private theorem blockInput_sum (k : ℕ) (M : Matrix ι ι ℚ) (v : Fin (2*k+3) × ι → ℚ)
    (j : ι) : ∑ i, blockInput k M v j i = (M *ᵥ fun l => v (0, l)) j := by
  rw [blockInput, shear_sum, onHeads_mulVec, if_pos rfl]

private theorem frameStep_good (k : ℕ)
    (hg : ∀ y : Fin (2*k+3) → ℚ, (∀ i, i ≠ 0 → ∃ z : ℤ, y i = z) →
      (∀ i, |(cycleMat k *ᵥ y) i| < 1) → |∑ i, y i| < 1 ∧ ((∑ i, y i) = 0 → y = 0))
    (M : Matrix ι ι ℚ) (hM : Good M) : Good (frameStep k M) := by
  intro z hz
  let v : Fin (2*k+3) × ι → ℚ := fun a => z a
  let w : ι → ℤ := fun j => z (0, j)
  let y := blockInput k M v
  have guard (j : ι) : |∑ i, y j i| < 1 ∧ ((∑ i, y j i) = 0 → y j = 0) :=
    hg (y j) (fun i hi => ⟨z (i, j), blockInput_tail k M v j i hi⟩) fun i => by
      rw [← frameStep_mulVec k M v i j]
      exact hz (i, j)
  have hsum (j : ι) : ∑ i, y j i = (M *ᵥ fun l => (w l : ℚ)) j := blockInput_sum k M v j
  have hw : w = 0 := hM w fun j => by rw [← hsum]; exact (guard j).1
  have hy (j : ι) : y j = 0 := (guard j).2 (by rw [hsum, hw]; simp [mulVec, dotProduct])
  funext ⟨i, j⟩
  by_cases hi : i = 0
  · subst i
    exact congrFun hw j
  · have htail := (blockInput_tail k M v j i hi).symm.trans (congrFun (hy j) i)
    change (z (i, j) : ℚ) = 0 at htail
    exact_mod_cast htail

private theorem sum_mulVec_cols {α : Type*} [Fintype α] (M : Matrix α α ℚ) (v : α → ℚ) :
    ∑ i, (M *ᵥ v) i = ∑ j, (∑ i, M i j) * v j := by
  simp only [mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_comm

private theorem frameStep_height (k : ℕ) (hs : ∀ j, ∑ i, cycleMat k i j = (3/2 : ℚ))
    (M : Matrix ι ι ℚ) (p : ι) (h : ℚ) (hM : Height M p h) :
    Height (frameStep k M) (0, p) ((3/2)*h) := by
  have total (v : Fin (2*k+3) × ι → ℚ) :
      ∑ a, (frameStep k M *ᵥ v) a = (3/2)*h*v (0, p) := calc
    _ = ∑ j, (3/2 : ℚ) * (M *ᵥ fun l => v (0, l)) j := by
      rw [Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [frameStep_mulVec]
      rw [sum_mulVec_cols]
      simp only [hs, ← Finset.mul_sum, blockInput_sum]
    _ = _ := by
      rw [← Finset.mul_sum, sum_mulVec_cols]
      simp [hM _, ite_mul, mul_assoc]
  intro a
  have ha := total (Pi.single a 1)
  rw [mulVec_single_one] at ha
  by_cases hap : a = (0, p)
  · subst a
    simpa using ha
  · simpa [hap, Pi.single_eq_of_ne (Ne.symm hap)] using ha

omit [DecidableEq ι] in
private theorem good_submatrix {ν : Type*} [Fintype ν] (f : ν ≃ ι)
    (M : Matrix ι ι ℚ) (hM : Good M) : Good (M.submatrix f f) := by
  intro z hz
  have hw : z ∘ f.symm = 0 := hM _ fun i => by
    simpa [submatrix_mulVec_equiv, Function.comp_def] using hz (f.symm i)
  funext i
  simpa using congrFun hw (f i)

private theorem height_submatrix {ν : Type*} [Fintype ν] [DecidableEq ν] (f : ν ≃ ι)
    (M : Matrix ι ι ℚ) (p : ι) (h : ℚ) (hM : Height M p h) :
    Height (M.submatrix f f) (f.symm p) h := by
  intro j
  change (∑ i, M (f i) (f j)) = _
  rw [f.sum_comp (fun i => M i (f j)), hM (f j)]
  simp only [f.eq_symm_apply]

open Filter in
open scoped Topology in
private theorem choose_block (n : ℕ) :
    ∃ k : ℕ, (1 + (1/2 : ℚ)^(2*k+3))^n < 9/8 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℚ))
    (by norm_num : (1/2 : ℚ) < 1)
  have hlim : Tendsto (fun b : ℕ => (1 + (1/2 : ℚ)^b)^n) atTop (𝓝 1) := by
    simpa only [add_zero, one_pow] using (ht.const_add 1).pow n
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const (by norm_num : (1 : ℚ) < 9/8))
  exact ⟨N, hN (2*N+3) (by omega)⟩

private theorem identity_good : Good (1 : Matrix ι ι ℚ) := by
  intro z hz
  funext i
  have hi : |(z i : ℚ)| < 1 := by simpa only [one_mulVec] using hz i
  obtain ⟨hl, hu⟩ := abs_lt.mp hi
  have hl' : -1 < z i := by exact_mod_cast hl
  have hu' : z i < 1 := by exact_mod_cast hu
  change z i = 0
  omega

/-- Substituting sufficiently long guarded blocks makes the ratio of determinant
magnitude to marked height arbitrarily small. -/
theorem small_frame
    (hg : ∀ (k : ℕ) (y : Fin (2*k+3) → ℚ), (∀ i, i ≠ 0 → ∃ z : ℤ, y i = z) →
      (∀ i, |(cycleMat k *ᵥ y) i| < 1) → |∑ i, y i| < 1 ∧ ((∑ i, y i) = 0 → y = 0))
    (hd : ∀ k, (cycleMat k).det = 1 + (1/2 : ℚ)^(2*k+3))
    (hs : ∀ k j, ∑ i, cycleMat k i j = (3/2 : ℚ)) :
    ∀ e : ℚ, 0 < e → ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (p : Fin n) (h : ℚ),
      Good M ∧ Height M p h ∧ 0 < h ∧ M.det ≠ 0 ∧ |M.det| < e*h := by
  intro e he
  have stage (t : ℕ) :
      ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (p : Fin n) (h : ℚ),
        Good M ∧ Height M p h ∧ 0 < h ∧ 0 < M.det ∧ M.det ≤ (3/4 : ℚ)^t * h := by
    induction t with
    | zero =>
      refine ⟨1, 1, 0, 1, identity_good, ?_, by norm_num, by simp, by norm_num⟩
      intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [Matrix.one_apply]
    | succ t ih =>
      obtain ⟨n, M, p, h, g, s, hpos, dpos, bound⟩ := ih
      obtain ⟨k, hk⟩ := choose_block n
      let B := frameStep k M
      let f := (Fintype.equivFin (Fin (2*k+3) × Fin n)).symm
      have hdet : B.det = (1 + (1/2 : ℚ)^(2*k+3))^n * M.det := by
        rw [show B.det = _ from frameStep_det k M, hd, Fintype.card_fin]
      refine ⟨_, B.submatrix f f, f.symm (0, p), (3/2)*h,
        good_submatrix f B (frameStep_good k (hg k) M g),
        height_submatrix f B _ _ (frameStep_height k (hs k) M p h s), by positivity, ?_, ?_⟩
      · rw [det_submatrix_equiv_self, hdet]
        positivity
      · rw [det_submatrix_equiv_self, hdet]
        calc _ ≤ (9/8)*M.det := mul_le_mul_of_nonneg_right hk.le dpos.le
             _ ≤ (9/8)*((3/4)^t*h) := mul_le_mul_of_nonneg_left bound (by norm_num)
             _ = _ := by rw [pow_succ]; ring
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one he (by norm_num : (3/4 : ℚ) < 1)
  obtain ⟨n, M, p, h, g, s, hpos, dpos, bound⟩ := stage t
  refine ⟨n, M, p, h, g, s, hpos, dpos.ne', ?_⟩
  rw [abs_of_pos dpos]
  exact bound.trans_lt (mul_lt_mul_of_pos_right ht hpos)

end Guarded
