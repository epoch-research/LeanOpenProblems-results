import Submission.Triangular

namespace Erdos1.Lattice
open Matrix Finset
set_option maxHeartbeats 1000000

private abbrev Sq (s : ℕ) := Matrix (Fin s) (Fin s) ℤ
private abbrev Rect (s : ℕ) := Matrix (Fin (s+1)) (Fin s) ℤ

/-- Adjoin a column on the left. -/
private def aug {s : ℕ} (x : Fin (s+1) → ℤ) (M : Rect s) : Sq (s+1) :=
  fun i => Fin.cons (x i) (M i)

private theorem aug_zero {s : ℕ} (x : Fin (s+1) → ℤ) (M : Rect s) (i : Fin (s+1)) :
    aug x M i 0 = x i := by simp [aug]

private theorem aug_succ {s : ℕ} (x : Fin (s+1) → ℤ) (M : Rect s) (i : Fin (s+1)) (j : Fin s) :
    aug x M i j.succ = M i j := by simp [aug]

private theorem det_aug {s : ℕ} (x : Fin (s+1) → ℤ) (M : Rect s) :
    (aug x M).det = ∑ i, (-1 : ℤ)^i.val * x i * (M.submatrix i.succAbove id).det := by
  rw [det_succ_column_zero]
  congr 1

private theorem mul_aug {s : ℕ} (B : Sq (s+1)) (x : Fin (s+1) → ℤ) (M : Rect s) :
    B * aug x M = aug (B *ᵥ x) (B * M) := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [mul_apply, mulVec, dotProduct, aug_zero]
  · simp [mul_apply, aug_succ]

private theorem aug_mulVec {s : ℕ} (v : Fin (s+1) → ℤ) (M : Rect s) (z : Fin (s+1) → ℤ) :
    aug v M *ᵥ z = z 0 • v + M *ᵥ (fun i => z i.succ) := by
  ext i
  simp [mulVec, dotProduct, Fin.sum_univ_succ, aug_zero, aug_succ,mul_comm]

/-- Coordinate shear: subtract sum of first s coordinates in the last one. -/
private def shear (s : ℕ) : Sq (s+1) :=
  fun i j => if i = Fin.last s ∧ j ≠ Fin.last s then -1 else (1 : Sq (s+1)) i j

private theorem shear_det (s : ℕ) : (shear s).det = 1 := by
  have hl : (shear s).IsLowerTriangular := by
    intro i j hj
    have hlt : i < j := hj
    have hne : i ≠ Fin.last s := ne_of_lt (hlt.trans_le (Fin.le_last _))
    simp [shear, hne, one_apply, hlt.ne]
  rw [det_of_isLowerTriangular _ hl]
  simp [shear]

private theorem shear_top {s} (x : Fin (s+1) → ℤ) (j : Fin s) :
    ((shear s) *ᵥ x) j.castSucc = x j.castSucc := by
  simp [mulVec, dotProduct, shear, one_apply]

private theorem shear_last {s} (x : Fin (s+1) → ℤ) :
    ((shear s) *ᵥ x) (Fin.last s) = x (Fin.last s) - ∑ j : Fin s, x j.castSucc := by
  simp [mulVec, dotProduct, shear, Fin.sum_univ_castSucc, sub_eq_add_neg, add_comm]

/-- Unit lower shift. -/
private def step (s : ℕ) : Rect s := fun i j => (1 : Sq (s+1)) i j.succ

private theorem aug_step_det {s : ℕ} (x : Fin (s+1) → ℤ) :
    (aug x (step s)).det = x 0 := by
  have h : (aug x (step s)).IsLowerTriangular := by
    intro i j hij
    have hij : i < j := hij
    exact Fin.cases (motive := fun j => i < j → aug x (step s) i j = 0) (fun hj : i < 0 => False.elim (Fin.not_lt_zero i hj))
      (fun j (hj : i < j.succ) => by simp [aug_succ, step, one_apply, hj.ne]) _ hij
  rw [det_of_isLowerTriangular _ h, Fin.prod_univ_succ]
  simp [aug_zero, aug_succ, step]

private theorem aug_step_mul {s : ℕ} (x : Fin (s+1) → ℤ) (M : Rect s) :
    aug x M * step s = M := by
  ext i j
  change (aug x M * (1 : Sq (s+1))) i j.succ = _
  rw [Matrix.mul_one, aug_succ]

/-- Integral saturation: each vector with zero augmented determinant is in the
  integral column span once there exists a unimodular completion. -/
private theorem in_image_of_aug_det {s : ℕ} (x v : Fin (s+1) → ℤ) (M : Rect s)
    (hunit : (aug x M).det = 1) (hv : (aug v M).det = 0) : ∃ w, M *ᵥ w = v := by
  let G := aug x M
  have hG : IsUnit G := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [show G.det = 1 from hunit]; exact isUnit_one)
  obtain ⟨z,hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hG v
  have heq : G * aug z (step s) = aug v M := by rw [mul_aug, hz, aug_step_mul]
  have hz0 : z 0 = 0 := by simpa [Matrix.det_mul, G, hunit, aug_step_det, hv] using congrArg Matrix.det heq
  exact ⟨_, by simpa [G, aug_mulVec, hz0] using hz⟩

/-- Signed coefficients of a minor normal; absolute values are restored by
  changing the signs of the coordinates in any proposed short relation. -/
private theorem box_rel_image {s : ℕ} (x v : Fin (s+1) → ℤ) (M : Rect s)
    (hunit : (aug x M).det = 1)
    (hv : ∑ i, v i * (((M.submatrix i.succAbove id).det.natAbs : ℕ) : ℤ) = 0) :
    ∃ w : Fin s → ℤ, ∀ i, |(M *ᵥ w) i| = |v i| := by
  let m (i : Fin (s+1)) := (M.submatrix i.succAbove id).det
  let q (i : Fin (s+1)) : ℤ := if m i < 0 then -1 else 1
  let y (i : Fin (s+1)) : ℤ := (-1)^i.val * v i * q i
  have hq i : q i * m i = (m i).natAbs := by
    simp only [q, Int.natCast_natAbs]
    split <;> rename_i h
    · simp [abs_of_neg h]
    · simp [abs_of_nonneg (le_of_not_gt h)]
  have hdet : (aug y M).det = 0 := by
    rw [det_aug, ← hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (-1 : ℤ)^i.val * ((-1)^i.val * v i * q i) * m i = _
    rw [← hq]
    have hsq : (-1 : ℤ)^i.val * (-1)^i.val = 1 := by rw [← mul_pow]; simp
    linear_combination (v i * q i * m i) * hsq
  obtain ⟨w,hw⟩ := in_image_of_aug_det x y M hunit hdet
  refine ⟨w, fun i => ?_⟩
  rw [hw]
  simp [y, abs_mul, abs_pow, q, apply_ite abs]

private def zeroLast {s : ℕ} (H : Sq s) : Rect s := fun i j => if hi : i.val < s then H ⟨i.val, hi⟩ j else 0

private theorem zeroLast_top {s : ℕ} (H : Sq s) (y : Fin s → ℤ) (i : Fin s) :
    ((zeroLast H) *ᵥ y) i.castSucc = (H *ᵥ y) i := by simp [zeroLast, mulVec,dotProduct]
private theorem zeroLast_last {s : ℕ} (H : Sq s) (y : Fin s → ℤ) :
    ((zeroLast H) *ᵥ y) (Fin.last s) = 0 := by simp [zeroLast, mulVec,dotProduct]

/-- `Xw` is `(Hw, -sum(Hw))`. -/
private def base {s : ℕ} (H : Sq s) : Rect s := shear s * zeroLast H

private theorem base_top {s : ℕ} (H : Sq s) (w : Fin s → ℤ) (i : Fin s) :
    (base H *ᵥ w) i.castSucc = (H *ᵥ w) i := by rw [base, ← mulVec_mulVec, shear_top, zeroLast_top]
private theorem base_bottom {s : ℕ} (H : Sq s) (w : Fin s → ℤ) :
    (base H *ᵥ w) (Fin.last s) = - ∑ i, (H *ᵥ w) i := by
  simp [base,← mulVec_mulVec, shear_last, zeroLast_top, zeroLast_last]

private theorem main_minors {s : ℕ} (H : Sq s) (i : Fin (s+1)) :
    ((base H).submatrix i.succAbove id).det.natAbs = H.det.natAbs := by
  let V := base (1 : Sq s)
  have hfac : base H = V * H := by
    change shear s * zeroLast H = (shear s * zeroLast 1) * H
    rw [Matrix.mul_assoc]
    congr 1
    ext r j
    by_cases hr : r.val < s <;> simp [zeroLast, mul_apply, hr, one_apply]
  let W := V.submatrix i.succAbove id
  have hu : IsUnit W := by
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro y
    let z := i.insertNth (α := fun _ => ℤ) (- ∑ j, y j) y
    have hz : ∑ r, z r = 0 := by
      rw [Fin.sum_univ_succAbove z i]
      simp [z, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    let w (j : Fin s) := z j.castSucc
    have he : V *ᵥ w = z := by
      ext r
      refine Fin.lastCases ?_ (fun j => ?_) r
      · rw [Fin.sum_univ_castSucc] at hz
        simp only [V, base_bottom, one_mulVec, w]
        omega
      · simp only [V, base_top, one_mulVec, w]
    refine ⟨w, funext fun j => ?_⟩
    change (V *ᵥ w) (i.succAbove j) = y j
    rw [he]
    exact Fin.insertNth_apply_succAbove ..
  have hw : W.det.natAbs = 1 := Int.natAbs_of_isUnit ((Matrix.isUnit_iff_isUnit_det W).mp hu)
  rw [hfac, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id,
    Matrix.det_mul, Int.natAbs_mul, hw, one_mul]

private theorem zeroLast_lower {s : ℕ} {H : Sq s} (ht : H.IsUpperTriangular)
    {i j : Fin s} (h : j ≤ i) : zeroLast H i.succ j = 0 := by
  dsimp only [zeroLast]
  split
  · apply ht
    change j.val < i.val + 1
    exact Nat.lt_succ_of_le h
  · rfl

private theorem completion {s : ℕ} (H : Sq s) (ht : H.IsUpperTriangular) (t : ℤ) :
    ∃ x, (aug x (t • base H + shear s * step s)).det = 1 := by
  let U : Rect s := t • zeroLast H + step s
  let B : Sq s := U.submatrix Fin.succ id
  have hb i j (h : j ≤ i) : B i j = (1 : Sq s) i j := by
    simp only [B, U, Matrix.submatrix_apply, id_eq, Matrix.add_apply, Matrix.smul_apply,
      zeroLast_lower ht h, smul_zero, zero_add, step, one_apply, Fin.succ_inj]
  have hBt : B.IsUpperTriangular := fun i j h => by
    change j < i at h
    rw [hb i j h.le]
    simp [one_apply, h.ne']
  have hBd : B.det = 1 := by rw [det_of_isUpperTriangular hBt]; simp [hb]
  let e : Fin (s+1) → ℤ := Pi.single 0 1
  have hUE : (aug e U).det = 1 := by
    rw [det_aug]
    rw [Finset.sum_eq_single 0]
    · simpa [e,B] using hBd
    · intro j _ hj
      simp [e, hj]
    · simp
  refine ⟨shear s *ᵥ e, ?_⟩
  have he : t • base H + shear s * step s = shear s * U := by
    dsimp only [U]
    rw [Matrix.mul_add,Matrix.mul_smul,base]
  rw [he,← mul_aug,det_mul,shear_det,hUE,one_mul]

private theorem exists_error_bound {s : ℕ} (H : Sq s) (hdet : H.det ≠ 0) (Q : Rect s) :
    ∃ C : ℕ, ∀ (w : Fin s → ℤ) (m : ℤ), 0 ≤ m → (∀ i, |(H *ᵥ w) i| ≤ m) →
       ∀ i, |(Q *ᵥ w) i| ≤ (C:ℤ) * m := by
  let B := Q * H.adjugate
  let C (i : Fin (s+1)) := ∑ j : Fin s, (B i j).natAbs
  refine ⟨∑ i, C i, ?_⟩
  intro w m hm hh i
  have hrow : C i ≤ ∑ i, C i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have he : (B *ᵥ (H *ᵥ w)) i = H.det * (Q *ᵥ w) i := by
    simp only [B,mulVec_mulVec,Matrix.mul_assoc,Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  calc
    |(Q *ᵥ w) i| ≤ |H.det| * |(Q *ᵥ w) i| := by
      have h : 1 ≤ |H.det| := by have := abs_pos.mpr hdet; omega
      exact le_mul_of_one_le_left (abs_nonneg _) h
    _ = |(B *ᵥ (H *ᵥ w)) i| := by rw [he,abs_mul]
    _ ≤ ∑ j, |B i j * (H *ᵥ w) j| := by
      change |∑ j, B i j * (H *ᵥ w) j| ≤ _
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |B i j| * m := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh _) (abs_nonneg _)
    _ = (C i : ℤ) * m := by simp [C, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hrow) hm

/-- Perturb an integral slice lattice into a primitive relation lattice with
  prescribed minimum, preserving all its unsigned leading cofactors. -/
theorem perturb_radix {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) (hdet : A.det ≠ 0)
    (hmin : ∀ w : Fin s → ℤ, (∀ i, |(A *ᵥ w) i| ≤ 1) → |∑ i, (A *ᵥ w) i| ≤ 1 → A *ᵥ w = 0) :
    ∃ X Q : Matrix (Fin (s+1)) (Fin s) ℤ, ∃ C : ℕ,
       (∀ i : Fin (s+1), (X.submatrix i.succAbove id).det.natAbs = A.det.natAbs) ∧
       ∀ t L : ℕ, L + 2*C ≤ 2*t → ∀ v : Fin (s+1) → ℤ, (∀ i, |v i| < (L:ℤ)) →
       (∑ i, v i * (((((t:ℤ) • X + Q).submatrix i.succAbove id).det.natAbs : ℕ) : ℤ)) = 0 →
       ∀ i, v i = 0 := by
  classical
  obtain ⟨H, ht, hR, hD⟩ := exists_triangular A
  have hdH : H.det ≠ 0 := fun he => by simp [he] at hD; exact hdet (Int.natAbs_eq_zero.mp hD.symm)
  let X := base H
  let Q := shear s * step s
  obtain ⟨C,hC⟩ := exists_error_bound H hdH Q
  refine ⟨X,Q,C,fun i => (main_minors H i).trans hD, ?_⟩
  intro t L hL v hv hrel
  have hX (w : Fin s → ℤ) (hh : ∀ r, |(X *ᵥ w) r| ≤ 1) : w = 0 := by
    have hwA : H *ᵥ w ∈ LinearMap.range A.mulVecLin := hR.le ⟨w,rfl⟩
    obtain ⟨z,hz⟩ := hwA
    change A *ᵥ z = H *ᵥ w at hz
    have hh' := hmin z (fun i => by simpa [hz, X, base_top] using hh i.castSucc)
      (by simpa [hz, X, base_bottom] using hh (Fin.last s))
    apply Matrix.mulVec_injective_of_det_ne_zero hdH
    rw [← hz, hh', mulVec_zero]
  obtain ⟨x,hx⟩ := completion H ht (t:ℤ)
  let D : Rect s := (t:ℤ) • X + Q
  obtain ⟨w,hw⟩ := box_rel_image x v D hx hrel
  suffices w = 0 by
    intro i; simpa [this] using (hw i).symm
  by_contra hn
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (univ : Finset (Fin (s+1)))
    (fun i => |(X *ᵥ w) i|) univ_nonempty
  let m := |(X *ᵥ w) i|
  have hle (j : Fin (s+1)) : |(X *ᵥ w) j| ≤ m := hmax j (mem_univ _)
  have hm : 2 ≤ m := by
    by_contra! hn'
    exact hn (hX _ fun j => (hle j).trans (by omega))
  have hQ := hC w m (by omega) (fun j => by simpa [X, base_top] using hle j.castSucc) i
  have ht' : (C:ℤ) ≤ t := by omega
  have h2 : (L:ℤ) + 2*C ≤ 2*t := by exact_mod_cast hL
  have hab : (t:ℤ)*m ≤ |(D *ᵥ w) i| + |(Q *ᵥ w) i| := by
    have he : (t:ℤ) * (X *ᵥ w) i = (D *ᵥ w) i - (Q *ᵥ w) i := by simp [D,add_mulVec,smul_mulVec]
    simpa [← he, abs_mul, m] using abs_sub ((D *ᵥ w) i) ((Q *ᵥ w) i)
  have hv' := hv i
  rw [← hw i] at hv'
  nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hm)]

end Erdos1.Lattice
