import Submission.ApproxSmith

/-! Cofactor normals and the complete integral kernel of a completed row basis. -/

open Matrix
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false


namespace DSSCounterexample.Approx

noncomputable def normal {R : Type*} [CommRing R] {d : ℕ}
    (B : Matrix (Fin d) (Fin (d+1)) R) (j : Fin (d+1)) : R :=
  Matrix.det (Fin.cons (Pi.single j 1) B)

lemma cons_update {R : Type*} [CommRing R] {d : ℕ}
    (B : Matrix (Fin d) (Fin (d+1)) R) (r v : Fin (d+1) → R) :
    Matrix.updateRow (Fin.cons r B) 0 v = Fin.cons v B := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Matrix.updateRow_apply]

lemma normal_dot {R : Type*} [CommRing R] {d : ℕ}
    (B : Matrix (Fin d) (Fin (d+1)) R) (v : Fin (d+1) → R) :
    Matrix.det (Fin.cons v B) = ∑ j, v j * normal B j := by
  have h := congrArg (fun A : Matrix (Fin (d+1)) (Fin (d+1)) R => A 0 0)
    (Matrix.mul_adjugate (Fin.cons v B))
  simpa [Matrix.mul_apply, Matrix.adjugate_apply, cons_update, normal] using h.symm

lemma normal_augment {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (j : Fin (d+1)) :
    normal (augment M) j = M.det := by
  unfold normal
  rw [Matrix.det_eq_sum_row_mul_submatrix_succAbove_succAbove_det _ 0 0 ?_]
  · have hsub : Matrix.submatrix (Fin.cons (Pi.single j (1 : ℤ)) (augment M))
        (Fin.succAbove 0) (Fin.succAbove 0) = M := by
      ext i k
      simp [Matrix.submatrix_apply, Fin.succAbove_zero, augment]
    rw [hsub]
    simp
  · intro i hi
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hi
    simp only [Fin.cons_succ]
    exact augment_balanced M i

lemma normal_smul {R : Type*} [CommRing R] {d : ℕ}
    (B : Matrix (Fin d) (Fin (d+1)) R) (c : R) (j : Fin (d+1)) :
    normal (c • B) j = c ^ d * normal B j := by
  have h := Matrix.det_updateRow_smul_left (Fin.cons (0 : Fin (d+1) → R) B)
    0 c (Pi.single j 1)
  have hc : c • (Fin.cons (0 : Fin (d+1) → R) B : Matrix (Fin (d+1)) (Fin (d+1)) R) =
      (Fin.cons (0 : Fin (d+1) → R) (c • B) : Matrix (Fin (d+1)) (Fin (d+1)) R) := by
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  rw [hc, cons_update, cons_update] at h
  simpa only [Fintype.card_fin, Nat.add_sub_cancel, normal] using h

lemma normal_map {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (B : Matrix (Fin d) (Fin (d+1)) R) (j : Fin (d+1)) :
    f (normal B j) = normal (B.map f) j := by
  rw [normal, f.map_det]
  congr 1
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [RingHom.mapMatrix_apply, Matrix.map_apply, Pi.single_apply]
  · simp [RingHom.mapMatrix_apply, Matrix.map_apply]

lemma full_kernel {d : ℕ} (B : Matrix (Fin d) (Fin (d+1)) ℤ)
    (r : Fin (d+1) → ℤ) (hu : IsUnit (Matrix.det (Fin.cons r B)))
    (v : Fin (d+1) → ℤ) (hv : ∑ j, v j * normal B j = 0) :
    ∃ m : Fin d → ℤ, Matrix.vecMul m B = v := by
  let W : Matrix (Fin (d+1)) (Fin (d+1)) ℤ := Fin.cons r B
  let m := Matrix.vecMul v W⁻¹
  have hmv : Matrix.vecMul m W = v := by
    dsimp [m]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul W hu, Matrix.vecMul_one]
  have hmzero : m 0 = 0 := by
    have h := Matrix.det_updateRow_sum W 0 m
    rw [← Matrix.vecMul_eq_sum, hmv] at h
    change Matrix.det (Matrix.updateRow (Fin.cons r B) 0 v) = m 0 * W.det at h
    rw [cons_update, normal_dot, hv] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hu.ne_zero
  refine ⟨fun i => m i.succ, ?_⟩
  rw [← hmv]
  ext j
  change (∑ i, m i.succ * B i j) = ∑ i, m i * W i j
  rw [Fin.sum_univ_succ, hmzero]
  simp [W]

end DSSCounterexample.Approx
