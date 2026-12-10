import Submission.BranchBase

/-! # Separation for covectors on a finite free integral domain -/

namespace Erdos66.Branch

open Matrix

variable {R : Type} [CommRing R] {b : ℕ}

/-- The multiplication pairing of an integral covector in the given basis. -/
private noncomputable def pairMat (e : Module.Basis (Fin b) ℤ R) (h : Fin b → ℤ) :
    Matrix (Fin b) (Fin b) ℤ :=
  fun i j ↦ e.constr ℤ h (e i * e j)

private theorem mulMat_cov (e : Module.Basis (Fin b) ℤ R) (a : R) (h : Fin b → ℤ) (i : Fin b) :
    (mulMat e a *ᵥ h) i = e.constr ℤ h (a * e i) := by
  simp only [mulMat, mulVec, dotProduct, Module.Basis.constr_apply_fintype,
    Module.Basis.equivFun_apply, zsmul_eq_mul, Int.cast_id]

private theorem pairMat_mulVec (e : Module.Basis (Fin b) ℤ R) (h x : Fin b → ℤ) :
    pairMat e h *ᵥ x = mulMat e (e.equivFun.symm x) *ᵥ h := by
  funext i
  rw [mulMat_cov, Module.Basis.equivFun_symm_apply, Finset.sum_mul, map_sum]
  simp_rw [smul_mul_assoc, map_smul]
  simp only [mulVec, dotProduct, pairMat, zsmul_eq_mul, Int.cast_id]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (e j), mul_comm (x j)]

/-- Multiplication by a nonzero element is injective; its determinant is the algebra norm. -/
private theorem mulMat_det_ne [IsDomain R] (e : Module.Basis (Fin b) ℤ R) {x : R} (hx : x ≠ 0) :
    (mulMat e x).det ≠ 0 := by
  have heq : mulMat e x = (Algebra.leftMulMatrix e x)ᵀ := by
    ext i j
    exact (Algebra.leftMulMatrix_eq_repr_mul e x j i).symm
  rw [heq, det_transpose, ← Algebra.norm_eq_matrix_det]
  exact (Algebra.norm_ne_zero_iff_of_basis e).2 hx

private theorem pairMat_det_ne [IsDomain R] (e : Module.Basis (Fin b) ℤ R) {h : Fin b → ℤ}
    (hh : h ≠ 0) : (pairMat e h).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [pairMat_mulVec] at hker
  exact hh (Matrix.eq_zero_of_mulVec_eq_zero
    (mulMat_det_ne e (e.equivFun.symm.map_ne_zero_iff.mpr hx)) hker)

private theorem det_natAbs_le {M : Matrix (Fin b) (Fin b) ℤ} {s : ℕ}
    (hM : ∀ i j, (M i j).natAbs ≤ s) : M.det.natAbs ≤ b.factorial * s^b := by
  have h : ∀ i j, (AbsoluteValue.abs : AbsoluteValue ℤ ℤ) (M i j) ≤ (s : ℤ) := by
    intro i j
    change |M i j| ≤ _
    rw [← Int.natCast_natAbs]
    exact_mod_cast hM i j
  have hd := Matrix.det_le h
  change |M.det| ≤ _ at hd
  rw [← Int.natCast_natAbs] at hd
  simp only [Fintype.card_fin, nsmul_eq_mul] at hd
  exact_mod_cast hd

private theorem pairMat_bound (e : Module.Basis (Fin b) ℤ R) :
    ∃ K : ℕ, 0 < K ∧ ∀ (h : Fin b → ℤ) (t : ℕ), (∀ i, (h i).natAbs ≤ t) →
      (pairMat e h).det.natAbs ≤ K * t^b := by
  classical
  let c (i j k : Fin b) := (e.repr (e i * e j) k).natAbs
  let C := ∑ i, ∑ j, ∑ k, c i j k
  have hC (i j : Fin b) : ∑ k, c i j k ≤ C := by
    calc
      ∑ k, c i j k ≤ ∑ j', ∑ k, c i j' k := Finset.single_le_sum (f := fun j' ↦ ∑ k, c i j' k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ C := Finset.single_le_sum (f := fun i' ↦ ∑ j', ∑ k, c i' j' k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨b.factorial * C^b + 1, Nat.zero_lt_succ _, ?_⟩
  intro h t ht
  have hent (i j : Fin b) : ((pairMat e h) i j).natAbs ≤ C * t := by
    simp only [pairMat, Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply,
      zsmul_eq_mul, Int.cast_id]
    calc
      _ ≤ _ := Int.natAbs_sum_le _ _
      _ ≤ ∑ k, c i j k * t := Finset.sum_le_sum fun k _ ↦ by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (ht k)
      _ = (∑ k, c i j k) * t := (Finset.sum_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (hC i j)
  calc
    _ ≤ _ := det_natAbs_le hent
    _ = (b.factorial * C^b) * t^b := by rw [mul_pow, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- A ring homomorphism evaluates a basis expansion by evaluating each basis element. -/
private theorem eval_repr {S : Type} [CommRing S] (e : Module.Basis (Fin b) ℤ R)
    (φ : R →+* S) (x : R) : ∑ i, (e.repr x i : S) * φ (e i) = φ x := by
  calc
    _ = φ (∑ i, e.repr x i • e i) := by simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast]
    _ = φ x := by rw [e.sum_repr]

private theorem eval_basis_nonzero {S : Type} [CommRing S] [Nontrivial S]
    (e : Module.Basis (Fin b) ℤ R) (φ : R →+* S) : ∃ i, φ (e i) ≠ 0 := by
  by_contra! H
  have h := eval_repr e φ 1
  simp [H] at h

/-- Row elimination at a nonzero coordinate of `u`. All rows but the pivot then contain
    a factor `p`, including when `z = 0`. -/
private theorem prime_pow_dvd_rank_one {p : ℕ} [Fact p.Prime] {M : Matrix (Fin b) (Fin b) ℤ}
    (z : ZMod p) (u : Fin b → ZMod p) (k : Fin b) (hk : u k ≠ 0)
    (hM : ∀ i j, (M i j : ZMod p) = z * u i * u j) :
    (p : ℤ)^(b-1) ∣ M.det := by
  classical
  let c (i : Fin b) : ℤ := if i = k then 0 else -((u i / u k).val : ℤ)
  let B : Matrix (Fin b) (Fin b) ℤ := fun i j ↦ M i j + c i * M k j
  have hdet : B.det = M.det := Matrix.det_eq_of_forall_row_eq_smul_add_const c k
    (by simp [c]) (fun _ _ ↦ rfl)
  have hd (i j : Fin b) (hi : i ≠ k) : (p : ℤ) ∣ B i j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simp only [B, Int.cast_add, Int.cast_mul, hM, c, if_neg hi, Int.cast_neg, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    field_simp [hk]
    ring
  let D : Matrix (Fin b) (Fin b) ℤ := fun i j ↦ B i j / (p : ℤ)
  have heq : B = ((p : ℤ) • D).updateRow k (B k) := by
    ext i j
    by_cases he : i = k
    · simp [he]
    · rw [Matrix.updateRow_ne he, Matrix.smul_apply, zsmul_eq_mul, Int.cast_id]
      exact (Int.mul_ediv_cancel' (hd i j he)).symm
  rw [← hdet, heq, Matrix.det_updateRow_smul_left, Fintype.card_fin]
  exact dvd_mul_right _ _

private theorem prime_pow_dvd_pair {p : ℕ} [Fact p.Prime] (e : Module.Basis (Fin b) ℤ R)
    (φ : R →+* ZMod p) (z : ZMod p) (h : Fin b → ℤ)
    (hφ : ∀ i, (h i : ZMod p) = z * φ (e i)) : p^(b-1) ∣ (pairMat e h).det.natAbs := by
  obtain ⟨k, hk⟩ := eval_basis_nonzero e φ
  have hM (i j : Fin b) : ((pairMat e h) i j : ZMod p) = z * φ (e i) * φ (e j) := by
    simp only [pairMat, Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply,
      zsmul_eq_mul, Int.cast_id, Int.cast_sum, Int.cast_mul, hφ]
    calc
      _ = z * ∑ k, (e.repr (e i * e j) k : ZMod p) * φ (e k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = _ := by rw [eval_repr, map_mul, mul_assoc]
  have H := prime_pow_dvd_rank_one z (fun i ↦ φ (e i)) k hk hM
  simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr H

private theorem sum_repr_pair (e : Module.Basis (Fin b) ℤ R) (h : Fin b → ℤ) (y a : R) :
    ∑ k, e.repr y k * e.constr ℤ h (e k * a) = e.constr ℤ h (y * a) := by
  conv_rhs => rw [← e.sum_repr y]
  rw [Finset.sum_mul, map_sum]
  simp_rw [smul_mul_assoc, map_smul]
  simp only [zsmul_eq_mul, Int.cast_id]

/-- The multiplication pairing intertwines multiplication on coefficients and on covectors. -/
private theorem mulMat_pair (e : Module.Basis (Fin b) ℤ R) (h : Fin b → ℤ) (a : R) :
    mulMat e a * pairMat e h = pairMat e h * (mulMat e a)ᵀ := by
  ext i j
  simp only [mul_apply, transpose_apply, mulMat, pairMat]
  rw [sum_repr_pair e h (a * e i) (e j)]
  calc
    _ = e.constr ℤ h ((a * e j) * e i) := by rw [mul_right_comm a]
    _ = ∑ k, e.repr (a * e j) k * e.constr ℤ h (e k * e i) := (sum_repr_pair ..).symm
    _ = _ := Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm (e k), mul_comm]

private theorem reduced_det_ne {r : ℕ} {M : Matrix (Fin b) (Fin b) ℤ} (hM : M.det ≠ 0)
    (hr : M.det.natAbs < r) : (M.map (Int.castRingHom (ZMod r))).det ≠ 0 := by
  intro h
  have hc : (M.det : ZMod r) = 0 := ((Int.castRingHom (ZMod r)).map_det M).trans h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc
  have hn : r ∣ M.det.natAbs := Int.natAbs_dvd_natAbs.mpr hd
  exact (Nat.not_le_of_lt hr) (Nat.le_of_dvd (Int.natAbs_pos.mpr hM) hn)

private theorem separating_functional [IsDomain R] (e : Module.Basis (Fin b) ℤ R)
    (h₀ : Fin b → ℤ) (h₀ne : h₀ ≠ 0) {r : ℕ} [Fact r.Prime] (hr : (pairMat e h₀).det.natAbs < r)
    (ψ : R →+* ZMod r) :
    ∃ L : (Fin b → ZMod r) →ₗ[ZMod r] ZMod r,
      (∀ a h, L (((mulMat e a).map (Int.castRingHom (ZMod r))).mulVec h) = ψ a * L h) ∧
      ∀ (h : Fin b → ℤ), L (fun i ↦ (h i : ZMod r)) = 0 → r ∣ (pairMat e h).det.natAbs := by
  classical
  let f := Int.castRingHom (ZMod r)
  let B := (pairMat e h₀).map f
  let A (a : R) := (mulMat e a).map f
  let u (i : Fin b) := ψ (e i)
  have hB : B.det ≠ 0 := reduced_det_ne (pairMat_det_ne e h₀ne) hr
  have hcomm (a : R) : A a * B = B * (A a)ᵀ := by
    simpa only [A, B, Matrix.map_mul, Matrix.transpose_map] using
      congrArg (fun M : Matrix (Fin b) (Fin b) ℤ ↦ M.map f) (mulMat_pair e h₀ a)
  have hu (a : R) : A a *ᵥ u = ψ a • u := by
    funext i
    change ∑ k, (e.repr (a * e i) k : ZMod r) * ψ (e k) = ψ a * ψ (e i)
    rw [eval_repr, map_mul]
  let v := B⁻¹ *ᵥ u
  have hv : B *ᵥ v = u := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB), Matrix.one_mulVec]
  have hvne : v ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := eval_basis_nonzero e ψ
    apply hi
    simpa only [h, Matrix.mulVec_zero, Pi.zero_apply, u] using congrFun hv.symm i
  have heig (a : R) : (A a)ᵀ *ᵥ v = ψ a • v := by
    apply Matrix.mulVec_injective_of_det_ne_zero hB
    calc
      B *ᵥ (A a)ᵀ *ᵥ v = (B * (A a)ᵀ) *ᵥ v := Matrix.mulVec_mulVec ..
      _ = A a *ᵥ (B *ᵥ v) := by rw [← hcomm]; exact (Matrix.mulVec_mulVec v (A a) B).symm
      _ = ψ a • u := by rw [hv, hu]
      _ = B *ᵥ (ψ a • v) := by rw [Matrix.mulVec_smul, hv]
  let L : (Fin b → ZMod r) →ₗ[ZMod r] ZMod r := dotProductBilin (ZMod r) (ZMod r) v
  have hL (a : R) (y : Fin b → ZMod r) : L (A a *ᵥ y) = ψ a * L y := by
    change v ⬝ᵥ (A a) *ᵥ y = ψ a * (v ⬝ᵥ y)
    rw [← Matrix.dotProduct_transpose_mulVec (A a) y v, heig, dotProduct_smul,
      dotProduct_comm y v, smul_eq_mul]
  refine ⟨L, hL, ?_⟩
  intro h hzero
  have hrow (i : Fin b) : ((pairMat e h).map f) i = A (e i) *ᵥ (fun j ↦ (h j : ZMod r)) := by
    funext j
    change f (e.constr ℤ h (e i * e j)) = _
    rw [← mulMat_cov]
    exact f.map_mulVec _ _ _
  have hker : (pairMat e h).map f *ᵥ v = 0 := by
    funext i
    change (((pairMat e h).map f) i) ⬝ᵥ v = 0
    rw [hrow, dotProduct_comm]
    change L (A (e i) *ᵥ _) = 0
    rw [hL, hzero, mul_zero]
  have hd := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hvne, hker⟩
  have hc : ((pairMat e h).det : ZMod r) = 0 := (f.map_det _).trans hd
  exact Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc)

/-- Simultaneous congruences at two primes separate small nonzero integral covectors. -/
theorem order_separation {R : Type} [CommRing R] [IsDomain R] [CharZero R] {b : ℕ}
    (hb : 0 < b) (e : Module.Basis (Fin b) ℤ R) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {p r : ℕ} [Fact p.Prime] [Fact r.Prime], N < r → r < p →
      ∀ (φ : R →+* ZMod p) (ψ : R →+* ZMod r),
      ∃ L : (Fin b → ZMod r) →ₗ[ZMod r] ZMod r,
        (∀ a h, L (((mulMat e a).map (Int.castRingHom (ZMod r))).mulVec h) = ψ a * L h) ∧
        ∀ (z : ZMod p) (h : Fin b → ℤ) (t : ℕ), h ≠ 0 → (∀ i, (h i).natAbs ≤ t) →
          (∀ i, (h i : ZMod p) = z * φ (e i)) → L (fun i ↦ (h i : ZMod r)) = 0 →
            p^(b-1) * r ≤ K * t^b := by
  obtain ⟨K, hK, hbound⟩ := pairMat_bound e
  let h₀ : Fin b → ℤ := fun _ ↦ 1
  have h₀ne : h₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, hb⟩)
  refine ⟨K, (pairMat e h₀).det.natAbs, hK, ?_⟩
  intro p r hp hr hNr hrp φ ψ
  obtain ⟨L, hL, hrdiv⟩ := separating_functional e h₀ h₀ne hNr ψ
  refine ⟨L, hL, ?_⟩
  intro z h t hh ht hφ hz
  have hcop : Nat.Coprime (p^(b-1)) r := ((Nat.coprime_primes hp.out hr.out).2 hrp.ne').pow_left _
  have hd := hcop.mul_dvd_of_dvd_of_dvd (prime_pow_dvd_pair e φ z h hφ) (hrdiv h hz)
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (pairMat_det_ne e hh)) hd).trans (hbound h t ht)

end Erdos66.Branch
