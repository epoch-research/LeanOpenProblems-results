import FormalConjecturesUtil

/-! # Primitive dyadic approximation of a codimension-one integer lattice -/

open Matrix Finset
namespace ErdosLattice8

/-- Complete a rectangular matrix by prepending the column `b`. -/
def complete {n : ℕ} {R : Type*} (b : Fin (n+1) → R) (K : Matrix (Fin (n+1)) (Fin n) R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R := fun i j ↦ Fin.cases (b i) (fun j ↦ K i j) j

@[simp] theorem complete_zero {n : ℕ} {R : Type*} (b : Fin (n+1) → R)
    (K : Matrix (Fin (n+1)) (Fin n) R) (i) : complete b K i 0 = b i := rfl

@[simp] theorem complete_succ {n : ℕ} {R : Type*} (b : Fin (n+1) → R)
    (K : Matrix (Fin (n+1)) (Fin n) R) (i) (j : Fin n) : complete b K i j.succ = K i j := rfl

/-- The integer matrices `P,Q` put `K` in rectangular diagonal form; no divisibility chain is required. -/
private theorem int_diag {n : ℕ} (K : Matrix (Fin (n+1)) (Fin n) ℤ)
    (hK : Function.Injective K.mulVec) :
    ∃ (P : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ) (a : Fin n → ℤ),
      IsUnit P.det ∧ IsUnit Q.det ∧ (∀ i, a i ≠ 0) ∧
      K * Q = (P.submatrix id Fin.castSucc) * Matrix.diagonal a := by
  classical
  obtain ⟨r, f⟩ := (LinearMap.range K.mulVecLin).smithNormalForm (Pi.basisFun ℤ (Fin (n+1)))
  have hr : r = n := by
    have hh := Module.finrank_eq_card_basis f.bN
    rwa [LinearMap.finrank_range_of_inj (show Function.Injective K.mulVecLin from hK),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin, eq_comm] at hh
  subst r
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair Fin.castSucc f.f (Fin.castSucc_injective _) f.f.injective
  let e := LinearEquiv.ofInjective K.mulVecLin (show Function.Injective K.mulVecLin from hK)
  let b := f.bM.reindex σ.symm
  let c := f.bN.map e.symm
  let P := (Pi.basisFun ℤ (Fin (n+1))).toMatrix b
  let Q := (Pi.basisFun ℤ (Fin n)).toMatrix c
  have hP (i j : Fin (n+1)) : P i j = b j i := by simp [P, Module.Basis.toMatrix_apply]
  have hQ (i j : Fin n) : Q i j = c j i := by simp [Q, Module.Basis.toMatrix_apply]
  refine ⟨P,Q, f.a, ?_, ?_, ?_, ?_⟩
  · change IsUnit ((Pi.basisFun ℤ (Fin (n+1))).det b)
    exact (Pi.basisFun ℤ (Fin (n+1))).isUnit_det b
  · change IsUnit ((Pi.basisFun ℤ (Fin n)).det c)
    exact (Pi.basisFun ℤ (Fin n)).isUnit_det c
  · intro i hi
    apply f.bN.ne_zero i
    exact Subtype.ext (by rw [f.snf i, hi, zero_smul]; rfl)
  · ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Matrix.submatrix_apply]
    simp_rw [hQ]
    have hj : K *ᵥ c j = f.a j • b j.castSucc := by
      change K.mulVecLin (c j) = _
      rw [show c j = e.symm (f.bN j) by exact Module.Basis.map_apply ..]
      change ((e (e.symm (f.bN j)) : LinearMap.range K.mulVecLin) : Fin (n+1) → ℤ) = _
      rw [e.apply_symm_apply, f.snf]
      simp [b,Module.Basis.reindex_apply,hσ]
    change (K *ᵥ c j) i = P i j.castSucc * f.a j
    rw [hj, hP, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- An upper triangular completion with unit diagonal, for the diagonal form. -/
private def bidiag {n : ℕ} (a : Fin n → ℤ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  fun i j ↦ Fin.cases (if i = 0 then 1 else 0) (fun h ↦
    (if i = h.castSucc then a h else 0) + (if i = h.succ then 1 else 0)) j

private theorem det_bidiag {n} (a : Fin n → ℤ) : (bidiag a).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro i _
    refine Fin.cases (by simp [bidiag]) (fun j ↦ ?_) i
    simp [bidiag, show j.succ ≠ j.castSucc from ne_of_gt Fin.castSucc_lt_succ]
  · intro i j hij
    refine Fin.cases ?_ (fun h ↦ ?_) j hij
    · intro h; change 0 < i at h; simp [bidiag, ne_of_gt h]
    · intro h; simp only [id_eq] at h; simp [bidiag, ne_of_gt h, ne_of_gt (Fin.castSucc_lt_succ.trans h)]

/-- Maximum absolute entry, zero on the empty vector. -/
def ht {ι : Type*} [Fintype ι] (v : ι → ℤ) : ℕ := univ.sup fun i ↦ (v i).natAbs

private theorem le_ht {ι} [Fintype ι] (v : ι → ℤ) (i) : (v i).natAbs ≤ ht v :=
  Finset.le_sup (s:=univ) (f:=fun j ↦ (v j).natAbs) (mem_univ i)

private def matrixSize {ι κ} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℤ) : ℕ :=
  ∑ i, ∑ j, (M i j).natAbs

private theorem ht_mulVec_le {ι κ} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℤ) (v : κ → ℤ) :
    ht (M *ᵥ v) ≤ matrixSize M * ht v := by
  classical
  apply Finset.sup_le
  intro i _
  calc ((M *ᵥ v) i).natAbs ≤ ∑ j, (M i j * v j).natAbs := Int.natAbs_sum_le _ _
       _ ≤ ∑ j, (M i j).natAbs * ht v := by
         gcongr with j; rw [Int.natAbs_mul]; gcongr; apply le_ht
       _ = (∑ j, (M i j).natAbs) * ht v := by rw [sum_mul]
       _ ≤ _ := by gcongr; exact single_le_sum (fun j _ ↦ Nat.zero_le (∑ k, (M j k).natAbs)) (mem_univ i)

private theorem ht_from_diag {n : ℕ} (P : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hP : IsUnit P.det)
    (a : Fin n → ℤ) (ha : ∀ j, a j ≠ 0) (v : Fin n → ℤ) :
    ht v ≤ matrixSize P⁻¹ * ht ((P.submatrix id Fin.castSucc * diagonal a) *ᵥ v) := by
  apply le_trans _ (ht_mulVec_le P⁻¹ _)
  have hh : P⁻¹ * P.submatrix id Fin.castSucc = (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ).submatrix id Fin.castSucc := by
    rw [← nonsing_inv_mul _ hP, submatrix_mul _ _ id id Fin.castSucc Function.bijective_id]; rfl
  apply Finset.sup_le
  intro i _
  apply le_trans _ (le_ht _ i.castSucc)
  rw [mulVec_mulVec, ← Matrix.mul_assoc, hh, ← mulVec_mulVec]
  simp only [mulVec, dotProduct, submatrix_apply, one_apply, id_eq]
  simp only [ite_mul, one_mul, zero_mul, Fin.castSucc_inj, Finset.sum_ite_eq, mem_univ, if_true]
  simp only [diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, if_true]
  rw [Int.natAbs_mul]; exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (ha i))

/-- For some unimodular domain change `Q`, the integer columns of `k K Q + W` extend to
an integer basis with the same extra column for every integer `k`. -/
theorem primitive_completion {n : ℕ} (K : Matrix (Fin (n+1)) (Fin n) ℤ)
    (hK : Function.Injective K.mulVec) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℤ) (b : Fin (n+1) → ℤ) (W : Matrix (Fin (n+1)) (Fin n) ℤ),
      IsUnit Q.det ∧ (∃ c : ℕ, ∀ v, ht (W *ᵥ v) ≤ c * ht ((K * Q) *ᵥ v)) ∧
      ∀ k : ℤ, IsUnit (complete b (k • (K * Q) + W)).det := by
  obtain ⟨P,Q,a,hP,hQ,ha,H⟩ := int_diag K hK
  refine ⟨Q, P.col 0, P.submatrix id Fin.succ, hQ, ?_, ?_⟩
  · refine ⟨matrixSize (P.submatrix id Fin.succ) * matrixSize P⁻¹, fun v ↦ ?_⟩
    rw [mul_assoc,H]
    exact (ht_mulVec_le _ _).trans (Nat.mul_le_mul_left _ (ht_from_diag P hP a ha v))
  intro k
  have heq : complete (P.col 0) (k • (K * Q) + P.submatrix id Fin.succ) = P * bidiag (k • a) := by
    ext i j
    refine Fin.cases ?_ (fun l ↦ ?_) j
    · simp [complete, Matrix.mul_apply, bidiag, Matrix.col, mul_ite]
    · simp [complete, H, Matrix.mul_apply, bidiag, Matrix.submatrix_apply, mul_add, Finset.sum_add_distrib,
        mul_ite, diagonal_apply, mul_comm]; ring
  rw [heq, det_mul, det_bidiag, mul_one]
  exact hP

private theorem ht_add_le {n} (x y : Fin n → ℤ) : ht (x + y) ≤ ht x + ht y := by
  apply Finset.sup_le
  intro i _
  exact (Int.natAbs_add_le _ _).trans (add_le_add (le_ht x i) (le_ht y i))

private theorem ht_nsmul {n} (k : ℕ) (x : Fin n → ℤ) : ht ((k : ℤ) • x) = k * ht x := by
  simp [ht, Finset.mul_sup₀, Int.natAbs_mul]

private theorem ht_neg {n} (x : Fin n → ℤ) : ht (-x) = ht x := by simp [ht]

/-- A unimodular completion gives a bounded-coefficient row test and ensures that its exact
integer kernel is the entire column lattice. -/
theorem cofactor_row {n : ℕ} (b : Fin (n+1) → ℤ) (T : Matrix (Fin (n+1)) (Fin n) ℤ)
    (h : IsUnit (complete b T).det) :
    ∃ a : Fin (n+1) → ℤ, (∀ i, (a i).natAbs = (T.submatrix i.succAbove id).det.natAbs) ∧
      ∀ v, a ⬝ᵥ v = 0 → ∃ u, T *ᵥ u = v := by
  let M := complete b T
  let a := M.adjugate.row 0
  refine ⟨a, ?_, ?_⟩
  · intro i
    simp only [a, row_def, adjugate_fin_succ_eq_det_submatrix, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
    rfl
  · intro v hv
    let y := M⁻¹ *ᵥ v
    have hy : y 0 = 0 := by
      change (M⁻¹ *ᵥ v) 0 = 0
      rw [M.inv_def, smul_mulVec, Pi.smul_apply, show (M.adjugate *ᵥ v) 0 = 0 from hv, smul_zero]
    refine ⟨y ∘ Fin.succ, ?_⟩
    have hMy : M *ᵥ y = v := by
      simp [y, mulVec_mulVec, mul_nonsing_inv M h]
    rw [← hMy]
    funext i
    change _ = ∑ j, M i j * y j
    rw [Fin.sum_univ_succ]
    simp [M,hy, Matrix.mulVec, dotProduct]

open Filter Topology

/-- Approximate an integer matrix with height separation `D` by saturated rows, at dyadic
scales, preserving every normalized maximal minor in absolute value in the limit. -/
theorem dyadic_row_approx {n : ℕ} (K : Matrix (Fin (n+1)) (Fin n) ℤ)
    {D : ℕ} (hD : 0 < D) (hmin : ∀ v ≠ 0, D ≤ ht (K *ᵥ v)) :
    ∃ rows : ℕ → Fin (n+1) → ℤ,
      (∀ g v, (∀ i, (v i : ℤ).natAbs < 2^g) → rows g ⬝ᵥ v = 0 → v = 0) ∧
      ∀ i, Tendsto (fun g ↦ ((rows g i).natAbs : ℝ) / ((2 : ℝ)^g)^n) atTop
        (𝓝 ((((K.submatrix i.succAbove id).det.natAbs : ℕ) : ℝ) / (D : ℝ)^n)) := by
  classical
  have hK : Function.Injective K.mulVec := by
    rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
    intro v hv
    by_contra hh
    have ha := hmin v hh
    change K *ᵥ v = 0 at hv
    simp [ht,hv,Finset.sup_const (Finset.univ_nonempty)] at ha
    omega
  obtain ⟨Q,b,W,hQ,⟨C,hC⟩,hunit⟩ := primitive_completion K hK
  let k := fun g ↦ 2^g / D + C + 1
  let T := fun g ↦ (k g : ℤ) • (K * Q) + W
  choose a ha hrow using fun g ↦ cofactor_row b (T g) (hunit (k g))
  refine ⟨a, ?_, ?_⟩
  · intro g v hv he
    obtain ⟨u, hu⟩ := hrow g v he
    by_contra hne
    have hu0 : u ≠ 0 := by rintro rfl; simp [eq_comm] at hu; exact hne hu
    have hh : D ≤ ht ((K * Q) *ᵥ u) := by
      rw [← mulVec_mulVec]
      apply hmin
      intro hzero
      apply hu0
      exact (Q.mulVec_injective_of_det_ne_zero hQ.ne_zero) (by simpa using hzero)
    have htri := ht_add_le v (-(W *ᵥ u))
    rw [← hu, show T g *ᵥ u + -(W *ᵥ u) = (k g : ℤ) • ((K * Q) *ᵥ u) by
      simp [T, add_mulVec, smul_mulVec], ht_nsmul, ht_neg] at htri
    have hlt : ht v < 2^g := (Finset.sup_lt_iff (by exact pow_pos (by decide) _)).mpr (fun i _ ↦ hv i)
    have hi := Nat.lt_div_mul_add (a:=2^g) hD
    have hb := (Nat.mul_le_mul_left (2^g / D + 1) hh)
    have hCu := hC u
    rw [hu] at htri
    simp only [k, Nat.add_mul, one_mul] at htri hb
    omega
  · intro i
    have ht2 : Tendsto (fun g : ℕ ↦ (2:ℝ)^g) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hinv := tendsto_inv_atTop_zero.comp ht2
    have hpow : Tendsto (fun g ↦ (k g : ℝ) / 2^g) atTop (𝓝 (D : ℝ)⁻¹) := by
      have hf := (tendsto_nat_floor_mul_div_atTop (a := (D : ℝ)⁻¹) (by positivity)).comp ht2
      have h₀ := hf.add (hinv.const_mul (C + 1 : ℝ))
      have hfloor (g : ℕ) : ⌊(D : ℝ)⁻¹ * 2^g⌋₊ = 2^g / D := by
        rw [show (D : ℝ)⁻¹ * 2^g = ((2^g : ℕ) : ℝ) / D by push_cast; ring]
        exact Nat.floor_div_eq_div (2^g) D
      convert h₀ using 1
      · funext g
        change _ = (⌊(D : ℝ)⁻¹ * 2^g⌋₊ : ℝ) / 2^g + _
        rw [hfloor]; simp [k, div_eq_mul_inv]; ring
      · simp
    let S : Matrix (Fin (n+1)) (Fin n) ℝ := (K*Q).map (Int.castRingHom ℝ)
    let F := fun g ↦ (((2 : ℝ)^g)⁻¹ • (T g).map (Int.castRingHom ℝ)).submatrix i.succAbove id
    have hFT : Tendsto F atTop (𝓝 ((D : ℝ)⁻¹ • S.submatrix i.succAbove id)) := by
      apply tendsto_pi_nhds.mpr; intro r
      apply tendsto_pi_nhds.mpr; intro j
      have hleft := hpow.mul_const (S (i.succAbove r) j)
      have hright := hinv.mul_const (W (i.succAbove r) j : ℝ)
      convert hleft.add hright using 1
      · ext g
        simp [F,T,S,Matrix.submatrix_apply,Matrix.map_apply, Matrix.mul_apply, div_eq_mul_inv]
        ring
      · simp
    have hv := continuous_abs.continuousAt.tendsto.comp (continuous_id.matrix_det.continuousAt.tendsto.comp hFT)
    have hsmall (j : ℕ) : |(F j).det| = ((a j i).natAbs : ℝ) / ((2 : ℝ)^j)^n := by
      rw [ha]
      have hs : F j = ((2:ℝ)^j)⁻¹ • (Int.castRingHom ℝ).mapMatrix ((T j).submatrix i.succAbove id) := rfl
      rw [hs, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det]
      simp [abs_mul, abs_of_nonneg (show 0 ≤ (2:ℝ) ^ j by positivity), Nat.cast_natAbs,
        div_eq_mul_inv, mul_comm]
    have hlim : |((D : ℝ)⁻¹ • S.submatrix i.succAbove id).det| =
        (((K.submatrix i.succAbove id).det.natAbs : ℝ)) / (D : ℝ)^n := by
      have hs : S.submatrix i.succAbove id = (Int.castRingHom ℝ).mapMatrix ((K*Q).submatrix i.succAbove id) := rfl
      rw [hs, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det,
        Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.det_mul]
      have hh : |(Q.det : ℝ)|=1 := by rcases Int.isUnit_iff.mp hQ with hh | hh <;> simp [hh]
      simp [abs_mul, abs_of_nonneg (show 0 ≤ (D:ℝ) by positivity), Nat.cast_natAbs,
        div_eq_mul_inv, mul_comm, hh]
    simpa only [Function.comp_def,id_eq,hsmall,hlim] using hv

end ErdosLattice8
