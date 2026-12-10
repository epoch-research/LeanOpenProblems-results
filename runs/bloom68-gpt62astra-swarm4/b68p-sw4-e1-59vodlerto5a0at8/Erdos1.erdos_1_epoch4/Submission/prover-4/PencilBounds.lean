import FormalConjecturesUtil

/-! # Integer normals of bordered matrix pencils -/

namespace Erdos1.PencilBounds

open Matrix Filter
open scoped Topology

variable {d : ℕ} {S : Type*}

/-- Adjoin `v` as column zero; the remaining columns are those of `A`. -/
def borderX (v : Fin (d + 1) → S) (A : Matrix (Fin (d + 1)) (Fin d) S) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) S :=
  fun i j => Fin.cases (v i) (A i) j

/-- The signed maximal minors, with the signs of expansion along column zero. -/
def normal (B : Matrix (Fin (d + 1)) (Fin d) ℤ) : Fin (d + 1) → ℤ :=
  fun i => (borderX (Pi.single i 1) B).det

private theorem det_borderX_expand [CommRing S] (v : Fin (d + 1) → S)
    (B : Matrix (Fin (d + 1)) (Fin d) S) :
    (borderX v B).det = ∑ i : Fin (d + 1), (-1) ^ (i : ℕ) * v i * (B.submatrix i.succAbove id).det := by
  rw [Matrix.det_succ_column_zero]
  rfl

/-- Explicit signed-minor formula, valid also for the empty minor (`d = 0`). -/
theorem normal_eq_signed_minor (B : Matrix (Fin (d + 1)) (Fin d) ℤ) (i : Fin (d + 1)) :
    normal B i = (-1) ^ (i : ℕ) * (B.submatrix i.succAbove id).det := by
  rw [normal, det_borderX_expand, Fintype.sum_eq_single i]
  · simp
  · intro j hji
    simp [Pi.single_eq_of_ne hji]

/-- Pairing with the normal is the determinant as a function of the first column. -/
theorem normal_dotProduct_eq_det (B : Matrix (Fin (d + 1)) (Fin d) ℤ) (x : Fin (d + 1) → ℤ) :
    normal B ⬝ᵥ x = (borderX x B).det := by
  rw [det_borderX_expand, dotProduct]
  simp_rw [normal_eq_signed_minor]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..

private theorem updateCol_borderX (v x : Fin (d + 1) → S)
    (B : Matrix (Fin (d + 1)) (Fin d) S) :
    (borderX v B).updateCol 0 x = borderX x B := by
  ext i j
  refine Fin.cases ?_ (fun t => ?_) j <;> simp [borderX]

/-- Replacing the border by `M *ᵥ y` multiplies its determinant by `y 0`. -/
private theorem det_borderX_mulVec (v : Fin (d + 1) → ℤ)
    (B : Matrix (Fin (d + 1)) (Fin d) ℤ) (y : Fin (d + 1) → ℤ) :
    (borderX (borderX v B *ᵥ y) B).det = y 0 * (borderX v B).det := by
  let M := borderX v B
  have h : M *ᵥ y = fun r => ∑ j, y j • M r j := by
    funext r
    simp only [Matrix.mulVec_apply_eq_sum, smul_eq_mul, mul_comm]
  rw [← updateCol_borderX v]
  change (M.updateCol 0 (M *ᵥ y)).det = y 0 * M.det
  rw [h, Matrix.det_updateCol_sum, smul_eq_mul]

/-- With a unimodular border, every integer vector annihilated by the normal is
an **integer** combination of the columns of `B`. -/
theorem exists_mulVec_of_normal_dotProduct_zero {v x : Fin (d + 1) → ℤ}
    {B : Matrix (Fin (d + 1)) (Fin d) ℤ} (hu : IsUnit (borderX v B).det)
    (hx : normal B ⬝ᵥ x = 0) : ∃ z : Fin d → ℤ, B *ᵥ z = x := by
  let M := borderX v B
  let y := M⁻¹ *ᵥ x
  have hy : M *ᵥ y = x := by
    rw [Matrix.mulVec_mulVec, M.mul_nonsing_inv hu, Matrix.one_mulVec]
  have hzero : y 0 = 0 := by
    have h := det_borderX_mulVec v B y
    change (borderX (M *ᵥ y) B).det = y 0 * M.det at h
    rw [hy, ← normal_dotProduct_eq_det, hx] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hu.ne_zero
  refine ⟨fun j => y j.succ, ?_⟩
  funext i
  simpa [M, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ, borderX, hzero] using congrFun hy i

private theorem tendsto_det_pencil_real (A E : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun k : ℕ => ((k : ℝ) • A + E).det / (k : ℝ) ^ d) atTop (𝓝 A.det) := by
  have hc : Continuous (fun t : ℝ => (A + t • E).det) := by fun_prop
  have hlim : Tendsto (fun k : ℕ => (A + (k : ℝ)⁻¹ • E).det) atTop (𝓝 A.det) := by
    simpa [Function.comp_def] using (hc.tendsto 0).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have heq : (k : ℝ) • (A + (k : ℝ)⁻¹ • E) = (k : ℝ) • A + E := by
    simp [smul_add, smul_smul, hk']
  rw [← heq, Matrix.det_smul, Fintype.card_fin, mul_div_cancel_left₀ _ (pow_ne_zero d hk')]

/-- The normalized cofactor of the integer pencil `k • A + E` tends to that
of `A`. No rank hypothesis is needed: the leading cofactor may be zero. -/
theorem tendsto_normal_pencil (A E : Matrix (Fin (d + 1)) (Fin d) ℤ) (i : Fin (d + 1)) :
    Tendsto (fun k : ℕ => (normal ((k : ℤ) • A + E) i : ℝ) / (k : ℝ) ^ d)
      atTop (𝓝 (normal A i : ℝ)) := by
  let minor (B : Matrix (Fin (d + 1)) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℝ :=
    (B.submatrix i.succAbove id).map (fun n => (n : ℝ))
  have hnormal (B : Matrix (Fin (d + 1)) (Fin d) ℤ) :
      (normal B i : ℝ) = (-1 : ℝ) ^ (i : ℕ) * (minor B).det := by
    simp only [normal_eq_signed_minor, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_det, minor]
  have hminor (k : ℕ) : minor ((k : ℤ) • A + E) = (k : ℝ) • minor A + minor E := by
    ext r j
    simp [minor, Matrix.submatrix_apply]
  simpa only [hnormal, hminor, mul_div_assoc] using
    (tendsto_det_pencil_real (minor A) (minor E)).const_mul ((-1 : ℝ) ^ (i : ℕ))

end Erdos1.PencilBounds
