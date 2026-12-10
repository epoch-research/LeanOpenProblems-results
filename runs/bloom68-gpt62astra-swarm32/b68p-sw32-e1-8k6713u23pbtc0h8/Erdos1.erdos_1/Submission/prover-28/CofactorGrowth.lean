import FormalConjecturesUtil

/-! # Determinants of affine perturbations and dyadic scaling -/

open Filter Matrix
open scoped Topology

namespace ErdosOne

/-- Affinely perturbed integer determinants have the expected limit after normalization. -/
theorem tendsto_det_affine_div {d : ℕ} {X : Type*} {l : Filter X}
    (A E : Matrix (Fin d) (Fin d) ℤ) (s : X → ℤ) (q : X → ℝ) (u : ℝ)
    (hs : Tendsto (fun k => (s k : ℝ) / q k) l (𝓝 u))
    (hq : Tendsto (fun k => (q k)⁻¹) l (𝓝 0)) :
    Tendsto (fun k => (((s k • A + E).det : ℤ) : ℝ) / (q k) ^ d) l
      (𝓝 (u ^ d * (A.det : ℝ))) := by
  let A' := A.map (Int.castRingHom ℝ)
  let E' := E.map (Int.castRingHom ℝ)
  have ht : Tendsto (fun k => ((s k : ℝ) / q k) • A' + (q k)⁻¹ • E') l (𝓝 (u • A')) := by
    simpa using (hs.smul (tendsto_const_nhds (x := A'))).add
      (hq.smul (tendsto_const_nhds (x := E')))
  have hh := (continuous_id.matrix_det.tendsto (u • A')).comp ht
  change Tendsto (fun k => det (((s k : ℝ) / q k) • A' + (q k)⁻¹ • E')) _ _ at hh
  simp only [id_eq, det_smul, Fintype.card_fin] at hh
  have hdet : A'.det = (A.det : ℝ) := (Int.cast_det A).symm
  rw [hdet] at hh
  apply hh.congr
  intro k
  have heq : ((s k : ℝ) / q k) • A' + (q k)⁻¹ • E' =
      (q k)⁻¹ • ((s k • A + E).map (Int.castRingHom ℝ)) := by
    ext i j
    change ((s k : ℝ) / q k) * (A i j : ℝ) + (q k)⁻¹ * (E i j : ℝ) =
      (q k)⁻¹ * (((s k • (A i j) + E i j : ℤ)) : ℝ)
    simp only [zsmul_eq_mul, Int.cast_id, Int.cast_mul, Int.cast_add, div_eq_mul_inv]
    ring
  rw [heq, det_smul, Fintype.card_fin, inv_pow]
  change _ * (((s k • A + E).map (fun x : ℤ => (x : ℝ))).det) = _
  rw [← Int.cast_det, div_eq_mul_inv, mul_comm]

/-- A fixed additive offset from a dyadic half-scale does not change the leading determinant. -/
theorem tendsto_det_offset_half {d : ℕ} (A E : Matrix (Fin d) (Fin d) ℤ) (b : ℤ) :
    Tendsto (fun k : ℕ => (((((2 : ℤ)^k + b) • A + E).det : ℤ) : ℝ) /
      ((2 : ℝ)^(k+1))^d) atTop (𝓝 ((1/2 : ℝ)^d * (A.det : ℝ))) := by
  let s := (fun k : ℕ => (2 : ℤ)^k + b)
  let q := (fun k : ℕ => (2 : ℝ)^(k+1))
  have hq : Tendsto (fun k => (q k)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
      (tendsto_add_atTop_nat 1)
  apply tendsto_det_affine_div A E s q _ _ hq
  have ht := (tendsto_const_nhds (x := (1/2 : ℝ))).add
    (tendsto_const_nhds (x := (b:ℝ)) |>.mul hq)
  simp only [mul_zero, add_zero] at ht
  apply ht.congr
  intro k
  dsimp [s, q]
  push_cast
  rw [pow_succ]
  field_simp


/-- In the zero-row-sum augmentation all (maximal) minors have the same absolute value. -/
theorem abs_minor_eq {d : ℕ} (A : Matrix (Fin (d+1)) (Fin d) ℤ) (h : ∑ j, A j = 0)
    (i j : Fin (d+1)) : |(A.submatrix i.succAbove id).det| = |(A.submatrix j.succAbove id).det| := by
  rw [Matrix.submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det _ h i j]
  rcases Int.units_eq_one_or (Int.negOnePow _) with h | h <;> rw [h] <;> simp [Units.smul_def]

/-- Uniform upper bound for all maximal minors of a column-sum-zero frame,
after a bounded offset from the half-dyadic scale. -/
theorem eventually_minors_offset_le {d : ℕ} (A E : Matrix (Fin (d+1)) (Fin d) ℤ)
    (hA : ∑ j, A j = 0) (j : Fin (d+1)) (b : ℤ) {C : ℝ}
    (hC : (1/2 : ℝ)^d * |((A.submatrix j.succAbove id).det : ℝ)| < C) :
    ∀ᶠ k : ℕ in atTop, ∀ i : Fin (d+1),
      ((((((2 : ℤ)^k + b) • A + E).submatrix i.succAbove id).det.natAbs) : ℝ) ≤
        C * (2 : ℝ)^(d*(k+1)) := by
  rw [eventually_all]
  intro i
  let M := A.submatrix i.succAbove id
  let D := E.submatrix i.succAbove id
  have ht := (tendsto_det_offset_half M D b).abs
  have hM : |(M.det : ℝ)| = |((A.submatrix j.succAbove id).det : ℝ)| := by
    exact_mod_cast abs_minor_eq A hA i j
  have hlt : |(1/2 : ℝ)^d * (M.det:ℝ)| < C := by
    rwa [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^d), hM]
  filter_upwards [ht.eventually_lt_const hlt] with k hk
  change |(((((2 : ℤ)^k + b) • M + D).det : ℤ) : ℝ) / ((2:ℝ)^(k+1))^d| < C at hk
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^(k+1))^d)] at hk
  have hf := (div_lt_iff₀ (by positivity : 0 < ((2:ℝ)^(k+1))^d)).mp hk
  rw [← pow_mul, Nat.mul_comm] at hf
  have he : (((((2 : ℤ)^k + b) • A + E).submatrix i.succAbove id)) =
      ((2 : ℤ)^k + b) • M + D := rfl
  rw [he]
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  exact hf.le

/-- Version for the standard augmentation by the negative row sum. -/
theorem eventually_snoc_det_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (E : Matrix (Fin (d+1)) (Fin d) ℤ) (T : ℕ) {C : ℝ}
    (hM : 0 ≤ M.det) (hC : (M.det : ℝ) < C * 2^d) :
    let P : Matrix (Fin (d+1)) (Fin d) ℤ := Fin.snoc M (fun j => -∑ i, M i j)
    ∀ᶠ k : ℕ in atTop, ∀ i : Fin (d+1),
      (((((((2^k+T : ℕ) : ℤ) • P + E).submatrix i.succAbove id).det.natAbs) : ℝ)) ≤
        C * (2:ℝ)^(d*(k+1)) := by
  intro P
  have h1 (i : Fin d) : P i.castSucc = M i := @Fin.snoc_castSucc d (fun _ => Fin d → ℤ) _ M i
  have h2 : P (Fin.last d) = fun j => -∑ i, M i j := @Fin.snoc_last d (fun _ => Fin d → ℤ) _ M
  have hs : ∑ i, P i = 0 := by
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin d, P i.castSucc) + P (Fin.last d) = 0
    rw [h2]
    simp_rw [h1]
    ext h
    change (∑ i : Fin d, (fun j : Fin d => M i j)) h + -∑ i, M i h = 0
    rw [Finset.sum_apply]
    simp
  have hd : P.submatrix (Fin.last d).succAbove id = M := by
    ext i j
    change P ((Fin.last d).succAbove i) j = M i j
    rw [Fin.succAbove_last, h1]
  have hM' : 0 ≤ (M.det:ℝ) := by exact_mod_cast hM
  have hC' : (1/2 : ℝ)^d * |((P.submatrix (Fin.last d).succAbove id).det : ℝ)| < C := by
    rw [hd, abs_of_nonneg hM', div_pow, one_pow, div_mul_eq_mul_div, one_mul]
    exact (div_lt_iff₀ (by positivity)).mpr hC
  simpa using eventually_minors_offset_le P E hs (Fin.last d) (T:ℤ) hC'

end ErdosOne
