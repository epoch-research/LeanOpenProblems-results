import Submission.Core

/-!
# Substitution by odd cycles

`subst_good` replaces each index of a separating matrix by a cycle. The
adjustment before the block-diagonal cycle matrix changes only block heads
and acts on block sums by the original matrix.
-/

namespace E1

open Matrix
open scoped BigOperators Matrix

/- `blockSum` collects each block into one coordinate, and `insertHead` is its
right inverse supported on the distinguished (zero) coordinate of each block. -/

private def blockSum (J ι : Type*) [DecidableEq ι] : Matrix ι (J × ι) ℚ :=
  Matrix.of fun i p => (1 : Matrix ι ι ℚ) i p.2

private def insertHead (J ι : Type*) [DecidableEq J] [Zero J] [DecidableEq ι] :
    Matrix (J × ι) ι ℚ :=
  Matrix.of fun p i => if p.1 = 0 then (1 : Matrix ι ι ℚ) p.2 i else 0

private def adjust (J : Type*) [DecidableEq J] [Zero J] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℚ) : Matrix (J × ι) (J × ι) ℚ :=
  1 + insertHead J ι * (Q - 1) * blockSum J ι

section Blocks

variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]

private theorem blockSum_mulVec (v : J × ι → ℚ) (i : ι) :
    (blockSum J ι *ᵥ v) i = ∑ j, v (j, i) := by
  simp [mulVec_apply_eq_sum, Fintype.sum_prod_type, blockSum, one_apply, ite_mul]

private theorem blockSum_mul {K : Type*} (B : Matrix (J × ι) K ℚ) (i : ι) (q : K) :
    (blockSum J ι * B) i q = ∑ j, B (j, i) q :=
  blockSum_mulVec (B.col q) i

private theorem blockDiagonal_mulVec_apply (C : ι → Matrix J J ℚ) (v : J × ι → ℚ)
    (j : J) (i : ι) :
    (blockDiagonal C *ᵥ v) (j, i) = (C i *ᵥ fun l => v (l, i)) j := by
  simp [mulVec_apply_eq_sum, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]

variable [DecidableEq J] [Zero J]

private theorem blockSum_insertHead : blockSum J ι * insertHead J ι = 1 := by
  ext i l
  rw [blockSum_mul]
  simp [insertHead]

omit [Fintype J] in
private theorem insertHead_mulVec (v : ι → ℚ) (p : J × ι) :
    (insertHead J ι *ᵥ v) p = if p.1 = 0 then v p.2 else 0 := by
  by_cases h : p.1 = 0 <;>
    simp [mulVec_apply_eq_sum, insertHead, h, one_apply, ite_mul]

private theorem adjust_mulVec_apply (Q : Matrix ι ι ℚ) (v : J × ι → ℚ) (p : J × ι) :
    (adjust J Q *ᵥ v) p = v p + if p.1 = 0 then ((Q - 1) *ᵥ blockSum J ι *ᵥ v) p.2 else 0 := by
  simp only [adjust, add_mulVec, one_mulVec, ← mulVec_mulVec, Pi.add_apply, insertHead_mulVec]

private theorem blockSum_adjust (Q : Matrix ι ι ℚ) :
    blockSum J ι * adjust J Q = Q * blockSum J ι := by
  rw [adjust, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    blockSum_insertHead, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul]
  abel

private theorem sum_adjust_mulVec (Q : Matrix ι ι ℚ) (v : J × ι → ℚ) (i : ι) :
    (∑ j, (adjust J Q *ᵥ v) (j, i)) = (Q *ᵥ blockSum J ι *ᵥ v) i := by
  rw [← blockSum_mulVec, mulVec_mulVec, blockSum_adjust, ← mulVec_mulVec]

private theorem det_adjust (Q : Matrix ι ι ℚ) : (adjust J Q).det = Q.det := by
  rw [adjust, det_one_add_mul_comm, ← Matrix.mul_assoc, blockSum_insertHead, Matrix.one_mul,
    add_comm, sub_add_cancel]

end Blocks

private theorem sum_column_mul {I J K : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℚ) (B : Matrix J K ℚ) {a : ℚ} (h : ∀ j, (∑ i, A i j) = a) (q : K) :
    (∑ i, (A * B) i q) = a * ∑ j, B j q := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [← Finset.sum_mul, h]

private theorem colsum_adjust {J ι : Type*} [Fintype J] [DecidableEq J] [Zero J]
    [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℚ) {s : ℚ} (h : ∀ i, (∑ l, Q l i) = s)
    (q : J × ι) : (∑ p, adjust J Q p q) = s := by
  calc
    (∑ p, adjust J Q p q) = ∑ i, ∑ j, adjust J Q (j, i) q := Fintype.sum_prod_type_right _
    _ = ∑ i, (blockSum J ι * adjust J Q) i q :=
      Finset.sum_congr rfl fun i _ => (blockSum_mul _ i q).symm
    _ = ∑ i, (Q * blockSum J ι) i q := by rw [blockSum_adjust]
    _ = s := by rw [sum_column_mul Q _ h]; simp [blockSum, one_apply]

private theorem subst_cycle_colsum (k : ℕ) (q : Fin (2 * k + 1)) :
    (∑ j, cycleQ k j q) = 3 / 2 := by
  norm_num [cycleQ, Matrix.add_apply, one_apply, Finset.sum_add_distrib]

private theorem colsum_cycleBlocks {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (q : Fin (2 * k + 1) × ι) :
    (∑ p, blockDiagonal (fun _ : ι => cycleQ k) p q) = 3 / 2 := by
  simp [Fintype.sum_prod_type, blockDiagonal_apply, subst_cycle_colsum]

/-- Replace each coordinate of a good matrix by an odd cycle. The cycle
hypotheses give the determinant factor and the separation test inside a block. -/
theorem subst_good {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℚ} {s : ℚ}
    (hg : Good Q s) (k : ℕ) (hd : (cycleQ k).det = 1 + (1/2 : ℚ)^(2*k+1))
    (hs : ∀ w : Fin (2*k+1) → ℚ, (∀ j, j ≠ 0 → ∃ z : ℤ, w j = z) →
      (∀ j, |(cycleQ k *ᵥ w) j| < 1) → |∑ j, w j| < 1 ∧ ((∑ j, w j) = 0 → w = 0)) :
    ∃ Q' : Matrix (Fin (2*k+1) × ι) (Fin (2*k+1) × ι) ℚ,
      Good Q' ((3/2)*s) ∧ Q'.det = (1+(1/2 : ℚ)^(2*k+1))^(Fintype.card ι)*Q.det := by
  let J := Fin (2*k+1)
  let T := adjust J Q
  let D := blockDiagonal (fun _ : ι => cycleQ k)
  have hdet : (D * T).det = (1+(1/2 : ℚ)^(2*k+1))^(Fintype.card ι)*Q.det := by
    simp [det_mul, D, T, det_adjust, hd]
  refine ⟨D * T, ⟨mul_pos (by norm_num) hg.spos, ?_, ?_, ?_⟩, hdet⟩
  · rw [hdet]
    exact mul_pos (pow_pos (by positivity) _) hg.dpos
  · intro q
    rw [sum_column_mul D T (colsum_cycleBlocks k), colsum_adjust Q hg.colsum]
  · intro y hy hsmall
    let x : J × ι → ℚ := fun p => (y p : ℚ)
    let z : ι → ℤ := fun i => ∑ j : J, y (j, i)
    let w := T *ᵥ x
    have hcollect : blockSum J ι *ᵥ x = fun i => (z i : ℚ) := by
      funext i
      simp [blockSum_mulVec, x, z]
    have hsum (i : ι) : (∑ j, w (j, i)) = (Q *ᵥ fun l => (z l : ℚ)) i := by
      change (∑ j, (adjust J Q *ᵥ x) (j, i)) = _
      rw [sum_adjust_mulVec, hcollect]
    -- Only the head of each block was adjusted, so the cycle test applies.
    have hblock (i : ι) : |∑ j, w (j, i)| < 1 ∧
        ((∑ j, w (j, i)) = 0 → (fun j => w (j, i)) = 0) := by
      apply hs (fun j => w (j, i))
      · intro j hj
        exact ⟨y (j, i), by simp [w, T, adjust_mulVec_apply, hj, x]⟩
      · intro j
        have h := hsmall (j, i)
        change |((D * T) *ᵥ x) (j, i)| < 1 at h
        simpa only [D, ← mulVec_mulVec, blockDiagonal_mulVec_apply, w] using h
    -- The short block sums force the integer vector z to vanish.
    have hztotal : (∑ i, z i) = 0 := (Fintype.sum_prod_type_right y).symm.trans hy
    have hz : z = 0 := hg.sep z hztotal fun i => by rw [← hsum]; exact (hblock i).1
    have hzero : blockSum J ι *ᵥ x = 0 := by
      funext i
      simp [hcollect, hz]
    have hwzero (i : ι) : (fun j => w (j, i)) = 0 :=
      (hblock i).2 (by rw [hsum, ← hcollect, hzero, mulVec_zero, Pi.zero_apply])
    -- With zero block sums there was no adjustment at all.
    have hwx : w = x := by
      funext p
      simp [w, T, adjust_mulVec_apply, hzero]
    funext ⟨j, i⟩
    have h : w (j, i) = 0 := congrFun (hwzero i) j
    rw [hwx] at h
    change (y (j, i) : ℚ) = 0 at h
    exact_mod_cast h

end E1
