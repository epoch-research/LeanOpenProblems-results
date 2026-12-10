import Submission.RealizeBase

/-! The maximal minors of the integral columns at large dyadic scales. -/

namespace DSS.Realization

open Matrix Filter
open scoped Topology

variable {n : ℕ}

/-- The balancing identity makes every maximal minor of the limiting matrix have
absolute determinant `|det D|`, including minors omitting an original row. -/
private theorem realBal_minor_abs (D : Matrix (Fin n) (Fin n) ℚ) (i : Fin (n+1)) :
    |((realBal D).submatrix i.succAbove id).det| = |(D.det : ℝ)| := by
  have hsum : ∑ k, realBal D k = 0 := by
    change (∑ k : Fin (n+1), fun j : Fin n ↦ realBal D k j) = (0 : Fin n → ℝ)
    funext j
    simp [Finset.sum_apply, Fin.sum_univ_castSucc]
  have hlast : (realBal D).submatrix (Fin.last n).succAbove id = (Rat.castHom ℝ).mapMatrix D := by
    ext k j
    simp
  rw [submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det _ hsum i (Fin.last n),
    hlast, ← RingHom.map_det]
  rcases Int.units_eq_one_or (Int.negOnePow ((i : ℤ) - (Fin.last n : ℤ))) with he | he <;>
    rw [he] <;> simp

/-- The last adjugate row is independent of the column used to complete the matrix. -/
private theorem adjRow_abs (C : Matrix (Fin (n+1)) (Fin n) ℤ) (v : Fin (n+1) → ℤ)
    (i : Fin (n+1)) : |((aug C v).adjugate (Fin.last n) i : ℝ)| =
      |((C.submatrix i.succAbove id).det : ℝ)| := by
  have hminor : (aug C v).submatrix i.succAbove (Fin.last n).succAbove = C.submatrix i.succAbove id := by
    ext k j
    simp [aug]
  rw [adjugate_fin_succ_eq_det_submatrix, hminor]
  simp [abs_mul, abs_pow]

/-- Rounding up gives the required lower bound with a bounded additive error,
so it does not change the limiting relative scale of the matrix. -/
private theorem roundScales (h : ℕ) (hh : 0 < h) (K : ℝ) :
    ∃ t : ℕ → ℤ, (∀ m : ℕ, (2 : ℝ)^m + K ≤ (t m : ℝ) * h) ∧
      Tendsto (fun m : ℕ ↦ ((t m : ℝ) * h) / (2 : ℝ)^m) atTop (𝓝 1) := by
  let q (m : ℕ) := (2 : ℝ)^m
  let t (m : ℕ) : ℤ := ⌈(q m + K) / h⌉
  have hp : 0 < (h : ℝ) := by exact_mod_cast hh
  have hlo (m : ℕ) : q m + K ≤ (t m : ℝ) * h := (div_le_iff₀ hp).mp (Int.le_ceil _)
  refine ⟨t, hlo, ?_⟩
  have hu (m : ℕ) : (t m : ℝ) * h - q m ≤ K + h := by
    have hu' : (t m : ℝ) < (q m + K) / h + 1 := Int.ceil_lt_add_one _
    have := (le_div_iff₀ hp).mp (show (t m : ℝ) - 1 ≤ (q m + K) / h by linarith)
    linarith
  have herr : Tendsto (fun m ↦ ((t m : ℝ) * h - q m) / q m) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := K) (.of_forall fun m ↦ by linarith [hlo m])
      (.of_forall hu) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  simpa [q, sub_div] using herr.add_const 1

/-- At a common arbitrarily large dyadic scale, all entries of the adjugate row satisfy
our determinant bound, and the columns have been scaled by at least `2^m + K`. -/
theorem chooseScale (D : Matrix (Fin n) (Fin n) ℚ) (hd : D.det ≠ 0)
    {h : ℕ} (hh : 0 < h) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ i j, (A i j : ℝ) = (h : ℝ) * (D i j : ℝ))
    (E : Matrix (Fin (n+1)) (Fin n) ℤ) (v : Fin (n+1) → ℤ) (K : ℝ) (m₀ : ℕ) :
    ∃ (m : ℕ) (t : ℤ), m₀ ≤ m ∧ (2 : ℝ)^m + K ≤ (t : ℝ) * h ∧
      ∀ i, |((aug (t • bal A + E) v).adjugate (Fin.last n) i : ℝ)| ≤
        2 * |(D.det : ℝ)| * ((2 : ℝ)^m)^n := by
  let q (m : ℕ) := (2 : ℝ)^m
  have hq (m : ℕ) : 0 < q m := by dsimp [q]; positivity
  have hqinf : Tendsto q atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨t, hround, hratio⟩ := roundScales h hh K
  let C (m : ℕ) := (t m • bal A + E)
  let N (m : ℕ) := (q m)⁻¹ • (C m).map (Int.castRingHom ℝ)
  have hN : Tendsto N atTop (𝓝 (realBal D)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hentry (m : ℕ) : N m i j =
        (((t m : ℝ) * h) / q m) * realBal D i j + (E i j : ℝ) / q m := by
      dsimp only [N, C]
      rw [perturbed_real hA]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.map_apply, Int.coe_castRingHom]
      ring
    change Tendsto (fun m ↦ ((t m : ℝ) * h) / q m) atTop (𝓝 1) at hratio
    simpa only [hentry, one_mul, add_zero] using
      (hratio.mul_const (realBal D i j)).add (hqinf.const_div_atTop (E i j : ℝ))
  have hscale (m : ℕ) (i : Fin (n+1)) : |((N m).submatrix i.succAbove id).det| =
      |((aug (C m) v).adjugate (Fin.last n) i : ℝ)| / (q m)^n := by
    rw [adjRow_abs]
    change |((q m)⁻¹ • (Int.castRingHom ℝ).mapMatrix ((C m).submatrix i.succAbove id)).det| = _
    rw [det_smul, ← RingHom.map_det]
    simp [abs_mul, abs_pow, abs_inv, abs_of_pos (hq m), div_eq_mul_inv, mul_comm]
  have hpos : 0 < |(D.det : ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
  have hAll : ∀ᶠ m : ℕ in atTop, ∀ i : Fin (n+1),
      |((aug (C m) v).adjugate (Fin.last n) i : ℝ)| ≤ 2 * |(D.det : ℝ)| * (q m)^n := by
    apply eventually_all.mpr
    intro i
    have hcont : Continuous (fun B : Matrix (Fin (n+1)) (Fin n) ℝ ↦ (B.submatrix i.succAbove id).det) :=
      (continuous_id.matrix_submatrix _ _).matrix_det
    have hi : Tendsto (fun m ↦ |((N m).submatrix i.succAbove id).det|) atTop
        (𝓝 |((realBal D).submatrix i.succAbove id).det|) := (hcont.continuousAt.tendsto.comp hN).abs
    rw [realBal_minor_abs] at hi
    filter_upwards [hi.eventually_lt_const (show |(D.det : ℝ)| < 2 * |(D.det : ℝ)| by linarith)] with m hm
    rw [hscale] at hm
    exact (div_le_iff₀ (pow_pos (hq m) n)).mp hm.le
  obtain ⟨m, hm, hbound⟩ := ((eventually_ge_atTop m₀).and hAll).exists
  exact ⟨m, t m, hm, hround m, hbound⟩

end DSS.Realization
