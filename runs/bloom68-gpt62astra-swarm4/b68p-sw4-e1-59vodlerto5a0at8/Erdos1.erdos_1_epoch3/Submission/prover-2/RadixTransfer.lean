import FormalConjecturesUtil

/-! # From critical-determinant templates to integer short rows

We use the delete-one-row determinants, in their original row order, as the
maximal minors of a `(d+1) × d` matrix.  All vector indices are labelled.
-/

open Matrix Finset Filter
open scoped Topology

namespace ErdosRadixTransfer

variable {d : ℕ}

/-- Delete row `i`, keeping all columns. -/
def minorMatrix {R : Type*} (P : Matrix (Fin (d+1)) (Fin d) R) (i : Fin (d+1)) :
    Matrix (Fin d) (Fin d) R := P.submatrix i.succAbove id

/-- Adjoin `c` as column zero; the original columns are numbered `j.succ`. -/
private def complete {R : Type*} (c : Fin (d+1) → R) (P : Matrix (Fin (d+1)) (Fin d) R) :
    Matrix (Fin (d+1)) (Fin (d+1)) R := of fun i => Fin.cons (c i) (P i)

private lemma det_complete_mul (c : Fin (d+1) → ℤ) (P : Matrix (Fin (d+1)) (Fin d) ℤ)
    (V : Matrix (Fin d) (Fin d) ℤ) :
    (complete c (P * V)).det = (complete c P).det * V.det := by
  rw [det_succ_column_zero, det_succ_column_zero (complete c P), Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  change _ * c i * (minorMatrix (P * V) i).det = (_ * c i * (minorMatrix P i).det) * V.det
  have h : minorMatrix (P * V) i = minorMatrix P i * V := rfl
  simp only [h, det_mul, mul_assoc]

private lemma mul_complete (U : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (c : Fin (d+1) → ℤ)
    (T : Matrix (Fin (d+1)) (Fin d) ℤ) :
    U * complete c T = complete (U *ᵥ c) (U * T) := by
  ext i j
  exact Fin.cases rfl (fun _ => rfl) j

/-- The lower shift, whose `j`-th column is the `j.succ`-th coordinate vector. -/
private def shift (d : ℕ) : Matrix (Fin (d+1)) (Fin d) ℤ :=
  (1 : Matrix (Fin (d+1)) _ ℤ).submatrix id Fin.succ

private lemma det_stair (T : Matrix (Fin (d+1)) (Fin d) ℤ)
    (hT : ∀ i j, j.val < i.val → T i j = 0) (t : ℤ) :
    (complete (Pi.single 0 1) (t • T + shift d)).det = 1 := by
  let M := complete (Pi.single 0 1) (t • T + shift d)
  have hdiag (i : Fin (d+1)) : M i i = 1 := by
    refine Fin.cases (by simp [M, complete]) (fun j => ?_) i
    simp [M, complete, shift, hT j.succ j (Nat.lt_succ_self _), one_apply]
  change M.det = 1
  rw [det_of_isUpperTriangular, show (∏ i, M i i) = 1 by simp [hdiag]]
  intro i j hij
  change j < i at hij
  revert hij
  refine Fin.cases (fun hi => ?_) (fun j hi => ?_) j
  · simp [M, complete, Pi.single_eq_of_ne hi.ne']
  · have hj : j.val < i.val := by change j.val + 1 < i.val at hi; omega
    simp [M, complete, shift, hT _ _ hj, one_apply, hi.ne']

/-- Integral lift certificate: the perturbation is *fixed*, not dependent on `t`. -/
private lemma completion_of_triangular
    (B T : Matrix (Fin (d+1)) (Fin d) ℤ) (U : Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (V : Matrix (Fin d) (Fin d) ℤ) (hU : IsUnit U.det) (hV : IsUnit V.det)
    (hB : B * V = U * T) (hT : ∀ i j, j.val < i.val → T i j = 0) :
    ∃ (c : Fin (d+1) → ℤ) (E : Matrix (Fin (d+1)) (Fin d) ℤ),
      ∀ t : ℤ, IsUnit (complete c (t • B + E)).det := by
  let E := U * shift d * V⁻¹
  let c := U *ᵥ Pi.single 0 1
  refine ⟨c, E, fun t => ?_⟩
  have h : (t • B + E) * V = U * (t • T + shift d) := by
    rw [Matrix.add_mul, Matrix.smul_mul, hB, Matrix.mul_add, Matrix.mul_smul]
    simp [E, Matrix.mul_assoc, V.nonsing_inv_mul hV]
  have e : (complete c (t • B + E)).det * V.det = U.det := by
    rw [← det_complete_mul, h, ← mul_complete, det_mul, det_stair _ hT, mul_one]
  exact isUnit_of_mul_isUnit_left (e.symm ▸ hU)

/-- With a unimodular completion there is no finite-index saturation loss:
any integer vector killed by the cofactor row comes from integer coefficients. -/
private lemma in_tail_of_dot_eq_zero (c : Fin (d+1) → ℤ) (P : Matrix (Fin (d+1)) (Fin d) ℤ)
    (hC : IsUnit (complete c P).det) (z : Fin (d+1) → ℤ)
    (hz : (∑ i, (complete c P).adjugate 0 i * z i) = 0) :
    ∃ w : Fin d → ℤ, P *ᵥ w = z := by
  let C := complete c P
  let y := C⁻¹ *ᵥ z
  have hy : C *ᵥ y = z := by simp [y, mulVec_mulVec, C.mul_nonsing_inv hC]
  have hy0 : y 0 = 0 := by
    change (C⁻¹ *ᵥ z) 0 = 0
    rw [C.nonsing_inv_apply hC, smul_mulVec]
    change _ * (∑ i, C.adjugate 0 i * z i) = 0
    rw [hz, mul_zero]
  refine ⟨fun j => y j.succ, (funext fun i => ?_).trans hy⟩
  change (∑ j : Fin d, P i j * y j.succ) = ∑ j : Fin (d+1), C i j * y j
  rw [Fin.sum_univ_succ, hy0, mul_zero, zero_add]
  rfl

private lemma abs_cofactor (c : Fin (d+1) → ℤ) (P : Matrix (Fin (d+1)) (Fin d) ℤ)
    (i : Fin (d+1)) : |(complete c P).adjugate 0 i| = |(minorMatrix P i).det| := by
  rw [adjugate_fin_succ_eq_det_submatrix, abs_mul]
  simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rfl

/-- Same short-box condition (including the `ℕ` radix) as `ErdosRadix.ShortFree`. -/
def ShortFree {n : ℕ} (a : Fin n → ℤ) (R : ℕ) : Prop :=
  ∀ z : Fin n → ℤ, (∑ i, a i * z i) = 0 → (∀ i, |z i| < R) → ∀ i, z i = 0

lemma ne_zero_of_shortFree {n R : ℕ} {a : Fin n → ℤ} (h : ShortFree a R) (hR : 1 < R)
    (i : Fin n) : a i ≠ 0 := by
  intro hi
  let z : Fin n → ℤ := Pi.single i 1
  have hz : (∑ j, a j * z j) = 0 := by simp [z, Pi.single_apply, hi]
  have hb (j) : |z j| < R := by
    have hR' : (1 : ℤ) < R := by exact_mod_cast hR
    by_cases e : j = i <;> simp [z, e] <;> omega
  simpa [z] using h z hz hb i

private lemma radix_inv_limit : Tendsto (fun k : ℕ => ((2:ℝ)^k)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))

/-- Round *up* after allowing for the loss `K`, but do not enlarge the leading scale. -/
private lemma radix_parameters (D K : ℝ) (hD : 0 < D) (hK : 0 ≤ K) :
    ∃ t : ℕ → ℤ, (∀ k, (2:ℝ)^k + K ≤ t k * D) ∧
      Tendsto (fun k => (t k : ℝ) / 2^k) atTop (𝓝 D⁻¹) := by
  let t (k : ℕ) : ℤ := ⌈((2:ℝ)^k + K) / D⌉
  have hl k : ((2:ℝ)^k + K) / D ≤ t k := Int.le_ceil _
  refine ⟨t, fun k => (div_le_iff₀ hD).mp (hl k), ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => D⁻¹)
    (h := fun k => D⁻¹ + (K/D + 1) * ((2:ℝ)^k)⁻¹) tendsto_const_nhds
  · simpa using (tendsto_const_nhds (x := D⁻¹)).add (radix_inv_limit.const_mul (K/D+1))
  · filter_upwards with k
    rw [le_div_iff₀ (by positivity)]
    calc D⁻¹ * 2^k = (2:ℝ)^k / D := by ring
         _ ≤ ((2:ℝ)^k + K) / D := by gcongr; linarith
         _ ≤ _ := hl k
  · filter_upwards with k
    rw [div_le_iff₀ (by positivity)]
    calc (t k : ℝ) ≤ ((2:ℝ)^k + K) / D + 1 := (Int.ceil_lt_add_one _).le
         _ = _ := by field_simp; ring

open scoped Matrix.Norms.Operator in
private lemma perturbation_bound (X E : Matrix (Fin (d+1)) (Fin d) ℝ)
    (L : Matrix (Fin d) (Fin (d+1)) ℝ) (hL : L * X = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ) (x : Fin d → ℝ), 0 ≤ s →
      (s-K) * ‖X *ᵥ x‖ ≤ ‖(s • X + E) *ᵥ x‖ := by
  let F := E * L
  refine ⟨‖F‖, norm_nonneg _, fun s x hs => ?_⟩
  have hE : F *ᵥ (X *ᵥ x) = E *ᵥ x := by simp [F, mulVec_mulVec, Matrix.mul_assoc, hL]
  have he := F.linfty_opNorm_mulVec (X *ᵥ x)
  rw [hE] at he
  have h := norm_le_add_norm_add (s • (X *ᵥ x)) (E *ᵥ x)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs] at h
  rw [add_mulVec, smul_mulVec, sub_mul]
  linarith

private lemma cast_pencil (B E : Matrix (Fin (d+1)) (Fin d) ℤ) (t : ℤ) :
    (t • B + E).map ((↑) : ℤ → ℝ) = (t : ℝ) • B.map (↑) + E.map (↑) := by
  ext i j
  simp [Matrix.smul_apply]

/-- Limit of the normalized pencil, then of each normalized maximal minor. -/
private lemma eventually_small_minors (B E : Matrix (Fin (d+1)) (Fin d) ℤ)
    (X : Matrix (Fin (d+1)) (Fin d) ℝ) (D : ℝ) (hD : 0 < D)
    (hB : B.map ((↑) : ℤ → ℝ) = D • X) (t : ℕ → ℤ)
    (ht : Tendsto (fun k => (t k : ℝ) / (2:ℝ)^k) atTop (𝓝 D⁻¹))
    (η ε : ℝ) (hη : ∀ i, |(minorMatrix X i).det| ≤ η) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ i, |((minorMatrix (t k • B + E) i).det : ℝ)| ≤
      (η + ε) * ((2:ℝ)^k)^d := by
  let P (k : ℕ) := t k • B + E
  let Q (k : ℕ) := ((2:ℝ)^k)⁻¹ • (P k).map ((↑) : ℤ → ℝ)
  have hQ : Tendsto Q atTop (𝓝 X) := by
    have e k : Q k = ((t k : ℝ) / 2^k) • B.map ((↑) : ℤ → ℝ) +
        ((2:ℝ)^k)⁻¹ • E.map ((↑) : ℤ → ℝ) := by
      simp only [Q, P, cast_pencil, smul_add, smul_smul, div_eq_inv_mul]
    rw [funext e]
    simpa only [hB, smul_smul, inv_mul_cancel₀ hD.ne', one_smul, zero_smul, add_zero] using
      (ht.smul (tendsto_const_nhds (x := B.map ((↑) : ℤ → ℝ)))).add
        (radix_inv_limit.smul (tendsto_const_nhds (x := E.map ((↑) : ℤ → ℝ))))
  apply eventually_all.mpr
  intro i
  have hc : Continuous (fun Y : Matrix (Fin (d+1)) (Fin d) ℝ => |(minorMatrix Y i).det|) :=
    ((continuous_id.matrix_submatrix i.succAbove id).matrix_det).abs
  have hh := (hc.tendsto X).comp hQ
  have hlt : ∀ᶠ k in atTop, |(minorMatrix (Q k) i).det| < η + ε :=
    hh.eventually_lt_const (lt_of_le_of_lt (hη i) (lt_add_of_pos_right _ hε))
  filter_upwards [hlt] with k hk
  have e : minorMatrix (Q k) i = ((2:ℝ)^k)⁻¹ • (minorMatrix (P k) i).map (Int.castRingHom ℝ) := rfl
  rw [e, det_smul, Fintype.card_fin, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    abs_mul, abs_of_pos (by positivity : 0 < ((2:ℝ)^k)⁻¹ ^ d), inv_pow, inv_mul_eq_div] at hk
  exact ((div_lt_iff₀ (by positivity)).mp hk).le

/-- Geometric step, after the unimodular completion has been produced. -/
private lemma rows_of_completion (B E : Matrix (Fin (d+1)) (Fin d) ℤ)
    (c : Fin (d+1) → ℤ) (hc : ∀ t : ℤ, IsUnit (complete c (t • B + E)).det)
    (X : Matrix (Fin (d+1)) (Fin d) ℝ) (D : ℝ) (hD : 0 < D)
    (hB : B.map ((↑) : ℤ → ℝ) = D • X) (L : Matrix (Fin d) (Fin (d+1)) ℝ)
    (hL : L * X = 1) (hmin : ∀ w : Fin d → ℤ, w ≠ 0 → 1 ≤ ‖X *ᵥ fun j => (w j : ℝ)‖)
    (η ε : ℝ) (hη : ∀ i, |(minorMatrix X i).det| ≤ η) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ a : Fin (d+1) → ℤ,
      (∀ i, a i ≠ 0 ∧ |(a i : ℝ)| ≤ (η+ε) * ((2:ℝ)^k)^d) ∧ ShortFree a (2^k) := by
  obtain ⟨K, hK, hbound⟩ := perturbation_bound X (E.map (↑)) L hL
  obtain ⟨t, ht, htlim⟩ := radix_parameters D K hD hK
  have hsize := eventually_small_minors B E X D hD hB t htlim η ε hη hε
  filter_upwards [hsize, eventually_ge_atTop 1] with k hk hk1
  let P := t k • B + E
  let a := (complete c P).adjugate 0
  have hP : P.map ((↑) : ℤ → ℝ) = ((t k : ℝ) * D) • X + E.map (↑) := by
    rw [cast_pencil, hB, smul_smul]
  have hs : ShortFree a (2^k) := by
    intro z hz hshort
    obtain ⟨w, rfl⟩ := in_tail_of_dot_eq_zero c P (hc (t k)) z hz
    by_cases hw : w = 0
    · simp [hw]
    exfalso
    let x (j : Fin d) := (w j : ℝ)
    have hsmall : ‖P.map ((↑) : ℤ → ℝ) *ᵥ x‖ < (2:ℝ)^k := by
      apply (pi_norm_lt_iff (by positivity)).mpr
      intro i
      rw [Real.norm_eq_abs]
      change |(P.map (Int.castRingHom ℝ) *ᵥ ((Int.castRingHom ℝ) ∘ w)) i| < _
      rw [← RingHom.map_mulVec]
      change |((P *ᵥ w) i : ℝ)| < (2:ℝ)^k
      exact_mod_cast hshort i
    have htk := ht k
    have hbase : 0 ≤ (2:ℝ)^k := by positivity
    have hb := hbound ((t k : ℝ) * D) x (by linarith)
    rw [hP] at hsmall
    have := mul_le_mul_of_nonneg_left (hmin w hw) (show 0 ≤ (t k : ℝ) * D - K by linarith)
    change _ ≤ _ * ‖X *ᵥ x‖ at this
    linarith
  refine ⟨a, fun i => ⟨ne_zero_of_shortFree hs (one_lt_pow₀ (by decide) (by omega)) i, ?_⟩, hs⟩
  rw [← Int.cast_abs, abs_cofactor, Int.cast_abs]
  exact hk i

/-- Apply Smith normal form to the **image submodule** of `B` over `ℤ`.
Pull its basis back to the domain and permute the ambient basis, putting the
`d` occupied rows at `Fin.castSucc j` before adding the lower shift. -/
private lemma integral_completion (B : Matrix (Fin (d+1)) (Fin d) ℤ)
    (hinj : Function.Injective B.mulVecLin) :
    ∃ (c : Fin (d+1) → ℤ) (E : Matrix (Fin (d+1)) (Fin d) ℤ),
      ∀ t : ℤ, IsUnit (complete c (t • B + E)).det := by
  classical
  let f := B.mulVecLin
  let e := LinearEquiv.ofInjective f hinj
  obtain ⟨n, s⟩ := f.range.smithNormalForm (Pi.basisFun ℤ (Fin (d+1)))
  have hn : n = d := by
    have h := (Module.finrank_eq_card_basis s.bN).symm.trans e.finrank_eq.symm
    simpa using h
  subst n
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Fin.castSucc s.f (Fin.castSucc_injective d) s.f.injective
  let u := s.bM.reindex σ.symm
  let v := s.bN.map e.symm
  let U := (Pi.basisFun ℤ (Fin (d+1))).toMatrix u
  let V := (Pi.basisFun ℤ (Fin d)).toMatrix v
  let T : Matrix (Fin (d+1)) (Fin d) ℤ := of fun i j => if i = j.castSucc then s.a j else 0
  have hcol (j : Fin d) : B *ᵥ v j = (s.bN j : Fin (d+1) → ℤ) := by
    change (e (e.symm (s.bN j)) : Fin (d+1) → ℤ) = _
    rw [e.apply_symm_apply]
  have hBT : B * V = U * T := by
    ext i j
    calc (B * V) i j = (B *ᵥ v j) i := rfl
         _ = s.a j * u j.castSucc i := by rw [hcol, s.snf]; simp [u, hσ]
         _ = (U * T) i j := by simp [Matrix.mul_apply, T, U, Module.Basis.toMatrix_apply, mul_comm]
  refine completion_of_triangular B T U V ?_ ?_ hBT ?_
  · exact (Pi.basisFun ℤ (Fin (d+1))).isUnit_det u
  · exact (Pi.basisFun ℤ (Fin d)).isUnit_det v
  · intro i j h
    have hij : i ≠ j.castSucc := by rintro rfl; exact lt_irrefl _ h
    simp [T, hij]

private lemma rational_left_inverse (A : Matrix (Fin (d+1)) (Fin d) ℚ) (hr : A.rank = d) :
    ∃ L : Matrix (Fin d) (Fin (d+1)) ℚ, L * A = 1 := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + _ = _ at h
  rw [hr, Module.finrank_pi, Fintype.card_fin] at h
  have hk : A.toLin'.ker = ⊥ := by
    rw [Matrix.toLin'_apply']
    exact Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨g, hg⟩ := A.toLin'.exists_leftInverse_of_injective hk
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] using
    congrArg LinearMap.toMatrix' hg

/-- A rational template is admissible if the open unit cube contains no image of
nonzero integer coefficients. This is a condition on `ℤ^d`, not on real vectors. -/
def Admissible (A : Matrix (Fin (d+1)) (Fin d) ℚ) : Prop :=
  ∀ w : Fin d → ℤ, w ≠ 0 → ∃ i, 1 ≤ |(A *ᵥ fun j => (w j : ℚ)) i|

/-- Uniform bound on the absolute maximal minors, using a real height parameter. -/
def MinorBound (A : Matrix (Fin (d+1)) (Fin d) ℚ) (η : ℝ) : Prop :=
  ∀ i, |((minorMatrix A i).det : ℝ)| ≤ η

/-- High-radix transfer, in fact valid for **every sufficiently large** `k`.
No decomposition, saturation, uniform inverse bound, or denominator hypotheses
are required from the user. -/
theorem eventually_short_rows (A : Matrix (Fin (d+1)) (Fin d) ℚ) (hr : A.rank = d)
    (ha : Admissible A) {η : ℝ} (hm : MinorBound A η) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ a : Fin (d+1) → ℤ,
      (∀ i, a i ≠ 0 ∧ |(a i : ℝ)| ≤ (η+ε) * ((2:ℝ)^k)^d) ∧ ShortFree a (2^k) := by
  let X := A.map ((↑) : ℚ → ℝ)
  have hD : (0:ℝ) < A.den := by exact_mod_cast Nat.pos_of_ne_zero A.den_ne_zero
  have hB : A.num.map ((↑) : ℤ → ℝ) = (A.den : ℝ) • X := by
    ext i j
    change (A.num i j : ℝ) = (A.den : ℝ) * (A i j : ℝ)
    rw [mul_comm]
    exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr A.den_ne_zero)).mp (A.num_div_den i j)
  obtain ⟨L, hL⟩ := rational_left_inverse A hr
  have hLX : L.map ((↑) : ℚ → ℝ) * X = 1 := by
    change L.map (Rat.castHom ℝ) * A.map (Rat.castHom ℝ) = 1
    rw [← Matrix.map_mul, hL]
    exact (Rat.castHom ℝ).mapMatrix.map_one
  have hxmin (w : Fin d → ℤ) (hw : w ≠ 0) : 1 ≤ ‖X *ᵥ fun j => (w j : ℝ)‖ := by
    obtain ⟨i, hi⟩ := ha w hw
    apply le_trans _ (norm_le_pi_norm _ i)
    rw [Real.norm_eq_abs]
    have e : (X *ᵥ fun j => (w j : ℝ)) i = ((A *ᵥ fun j => (w j : ℚ)) i : ℝ) := by
      simp [X, mulVec, dotProduct]
    rw [e]
    exact_mod_cast hi
  have hinj : Function.Injective A.num.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w h
    by_contra hw
    let x (j : Fin d) := (w j : ℝ)
    have he : A.num.map ((↑) : ℤ → ℝ) *ᵥ x = 0 := by
      funext i
      change (A.num.map (Int.castRingHom ℝ) *ᵥ ((Int.castRingHom ℝ) ∘ w)) i = 0
      rw [← RingHom.map_mulVec]
      change A.num *ᵥ w = 0 at h
      simp [h]
    rw [hB, smul_mulVec, smul_eq_zero] at he
    have hh := hxmin w hw
    change 1 ≤ ‖X *ᵥ x‖ at hh
    simp [he.resolve_left hD.ne'] at hh
    linarith
  obtain ⟨c, E, hc⟩ := integral_completion A.num hinj
  apply rows_of_completion A.num E c hc X A.den hD hB (L.map (↑)) hLX hxmin η ε _ hε
  intro i
  have e := (Rat.castHom ℝ).map_det (minorMatrix A i)
  change ((minorMatrix A i).det : ℝ) = (minorMatrix X i).det at e
  rw [← e]
  exact hm i

/-- The requested existential transfer. `((2 : ℝ)^k)^d = 2^(k*d)`. -/
theorem exists_short_row (A : Matrix (Fin (d+1)) (Fin d) ℚ) (hr : A.rank = d)
    (ha : Admissible A) {η : ℝ} (hm : MinorBound A η) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (a : Fin (d+1) → ℤ), 1 ≤ k ∧
      (∀ i, a i ≠ 0 ∧ |(a i : ℝ)| ≤ (η+ε) * ((2:ℝ)^k)^d) ∧ ShortFree a (2^k) := by
  obtain ⟨k, hk, a, h⟩ := ((eventually_ge_atTop 1).and (eventually_short_rows A hr ha hm hε)).exists
  exact ⟨k, a, hk, h⟩

/-- The interface to `ErdosRadix.no_bound_of_short_rows`. The natural height `H`
is the actual largest absolute entry: there is no extra `+1` from rounding it. -/
theorem short_rows_of_small_templates
    (htemplates : ∀ C > (0 : ℝ), ∃ (d : ℕ) (A : Matrix (Fin (d+1)) (Fin d) ℚ) (η : ℝ),
      A.rank = d ∧ Admissible A ∧ MinorBound A η ∧ η < C) :
    ∀ C > (0 : ℝ), ∃ (d k H : ℕ) (a : Fin (d+1) → ℤ),
      H ≠ 0 ∧ (∀ i, a i ≠ 0 ∧ (a i).natAbs ≤ H) ∧ ShortFree a (2^k) ∧
      (H : ℝ) ≤ C * (2^k)^d := by
  intro C hC
  obtain ⟨d, A, η, hr, ha, hm, hη⟩ := htemplates C hC
  obtain ⟨k, a, _, hab, hs⟩ := exists_short_row A hr ha hm (sub_pos.mpr hη)
  obtain ⟨j, hj⟩ := Finite.exists_max (fun i => (a i).natAbs)
  refine ⟨d, k, (a j).natAbs, a, (Int.natAbs_pos.mpr (hab j).1).ne',
    fun i => ⟨(hab i).1, hj i⟩, hs, ?_⟩
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  simpa only [show η + (C-η) = C by ring] using (hab j).2

#print axioms eventually_short_rows
#print axioms exists_short_row
#print axioms short_rows_of_small_templates

end ErdosRadixTransfer
