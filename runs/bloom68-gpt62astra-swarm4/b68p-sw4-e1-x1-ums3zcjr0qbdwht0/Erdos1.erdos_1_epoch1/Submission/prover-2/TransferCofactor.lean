import FormalConjecturesUtil

/-! # Cofactor transfer from a unimodular approximation to an integer box -/

namespace Erdos1.Transfer

open Filter Matrix Topology

variable {d : ℕ}

/-- Absolute value of a coordinate of the cofactor normal to the last `d` columns. -/
private def cofactorSize (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (i : Fin (d + 1)) : ℕ :=
  (A.adjugate 0 i).natAbs

/-- All maximal minors of the limiting matrix have the same absolute value. -/
private theorem abs_det_minor (T : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (hzero : ∀ j, ∑ i, T i j = 0) (i : Fin (d + 1)) :
    |(T.submatrix i.succAbove id).det| = |(T.submatrix Fin.castSucc id).det| := by
  have hz : ∑ k, T k = 0 := by
    ext j
    exact (Finset.sum_apply j Finset.univ (fun k => T k)).trans (hzero j)
  rw [submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det T hz i (Fin.last d),
    Fin.succAbove_last, Units.smul_def, abs_zsmul, Int.abs_negOnePow, one_smul]

private noncomputable def scaledMinor (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (B : ℝ)
    (i : Fin (d + 1)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c => (A (i.succAbove r) c.succ : ℝ) / B

/-- Normalizing each column by `B` normalizes its cofactor by `B ^ d`. -/
private theorem abs_det_scaledMinor (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (B : ℝ)
    (hB : 0 < B) (i : Fin (d + 1)) :
    |(scaledMinor A B i).det| = (cofactorSize A i : ℝ) / B ^ d := by
  let D := A.submatrix i.succAbove Fin.succ
  have hA : |A.adjugate 0 i| = |D.det| := by
    rw [adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rfl
  have heq : scaledMinor A B i = B⁻¹ • D.map (fun x : ℤ => (x : ℝ)) := by
    ext r c
    simp [scaledMinor, D, div_eq_inv_mul]
  rw [heq, det_smul, Fintype.card_fin, ← Int.cast_det, abs_mul, abs_pow, abs_inv,
    abs_of_pos hB, inv_pow, ← Int.cast_abs, cofactorSize, Nat.cast_natAbs, hA, div_eq_inv_mul]

private theorem tendsto_cofactorSize (T : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (hzero : ∀ j, ∑ i, T i j = 0) (M : ℕ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (hconv : ∀ i j, Tendsto (fun n : ℕ => (M n i j.succ : ℝ) / 2 ^ n) atTop (𝓝 (T i j)))
    (i : Fin (d + 1)) :
    Tendsto (fun n : ℕ => (cofactorSize (M n) i : ℝ) / ((2 : ℝ) ^ n) ^ d) atTop
      (𝓝 |(T.submatrix Fin.castSucc id).det|) := by
  let H (n : ℕ) := scaledMinor (M n) (2 ^ n) i
  have hm : Tendsto H atTop (𝓝 (T.submatrix i.succAbove id)) :=
    tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr fun c => hconv (i.succAbove r) c
  have hd : Continuous (fun D : Matrix (Fin d) (Fin d) ℝ => |D.det|) :=
    continuous_id.matrix_det.abs
  have h := (hd.tendsto _).comp hm
  change Tendsto (fun n => |(H n).det|) _ (𝓝 |(T.submatrix i.succAbove id).det|) at h
  have hsize (n : ℕ) := abs_det_scaledMinor (M n) (2 ^ n) (by positivity) i
  simpa only [H, hsize, abs_det_minor T hzero i] using h

private theorem eventually_cofactor_bounds (T : Matrix (Fin (d + 1)) (Fin d) ℝ) {ε : ℝ}
    (hzero : ∀ j, ∑ i, T i j = 0) (hdet : 0 < |(T.submatrix Fin.castSucc id).det|)
    (hsmall : |(T.submatrix Fin.castSucc id).det| < ε)
    (M : ℕ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (hconv : ∀ i j, Tendsto (fun n : ℕ => (M n i j.succ : ℝ) / 2 ^ n) atTop (𝓝 (T i j))) :
    ∀ᶠ n : ℕ in atTop, ∀ i, 0 < cofactorSize (M n) i ∧
      (cofactorSize (M n) i : ℝ) ≤ ε * ((2 : ℝ) ^ n) ^ d := by
  apply eventually_all.mpr
  intro i
  have h := tendsto_cofactorSize T hzero M hconv i
  filter_upwards [h.eventually_const_lt hdet, h.eventually_lt_const hsmall] with n hlo hhi
  have hp : 0 < ((2 : ℝ) ^ n) ^ d := by positivity
  refine ⟨?_, ((div_lt_iff₀ hp).mp hhi).le⟩
  have hpos : 0 < (cofactorSize (M n) i : ℝ) := by
    simpa only [zero_mul] using (lt_div_iff₀ hp).mp hlo
  exact_mod_cast hpos

/-- A vector killed by the first row of the adjugate is an integral combination
of the last `d` columns, since a unimodular matrix has an integral inverse. -/
private theorem exists_tail_of_adjugate_zero (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (hunit : IsUnit A.det) (x : Fin (d + 1) → ℤ) (hx : (A.adjugate *ᵥ x) 0 = 0) :
    ∃ w : Fin d → ℤ, ∀ i, ∑ j, A i j.succ * w j = x i := by
  let v := A⁻¹ *ᵥ x
  have hv : A *ᵥ v = x := by
    simp only [v, mulVec_mulVec, mul_nonsing_inv A hunit, one_mulVec]
  have hv0 : v 0 = 0 := by
    simp only [v, inv_def, smul_mulVec, Pi.smul_apply, hx, smul_zero]
  refine ⟨fun j => v j.succ, fun i => ?_⟩
  have hi := congrFun hv i
  change ∑ j, A i j * v j = x i at hi
  simpa only [Fin.sum_univ_succ, hv0, mul_zero, zero_add] using hi

/-- Clear the positive dyadic denominator in the admissibility hypothesis. -/
private theorem tail_bound_of_scaled (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (n : ℕ)
    (hadm : ∀ w : Fin d → ℤ, w ≠ 0 →
      ∃ i, 1 ≤ |∑ j, ((A i j.succ : ℝ) / 2 ^ n) * (w j : ℝ)|)
    (w : Fin d → ℤ) (hw : w ≠ 0) :
    ∃ i, ((2 ^ n : ℕ) : ℤ) ≤ |∑ j, A i j.succ * w j| := by
  obtain ⟨i, hi⟩ := hadm w hw
  refine ⟨i, ?_⟩
  have heq : ∑ j, ((A i j.succ : ℝ) / 2 ^ n) * (w j : ℝ) =
      ((∑ j, A i j.succ * w j : ℤ) : ℝ) / 2 ^ n := by
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div, div_mul_eq_mul_div]
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  rw [heq, abs_div, abs_of_pos hp, le_div_iff₀ hp, one_mul] at hi
  exact_mod_cast hi

/-- A short relation among the unsigned cofactors would give a short vector
in the lattice spanned by the last columns. -/
private theorem cofactor_relation_free (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (B : ℕ)
    (hunit : IsUnit A.det) (hlong : ∀ w : Fin d → ℤ, w ≠ 0 →
      ∃ i, (B : ℤ) ≤ |∑ j, A i j.succ * w j|)
    (z : Fin (d + 1) → ℤ) (hz : ∀ i, |z i| < (B : ℤ))
    (hrel : ∑ i, z i * (cofactorSize A i : ℤ) = 0) : ∀ i, z i = 0 := by
  let x (i : Fin (d + 1)) := if 0 ≤ A.adjugate 0 i then z i else -z i
  have hxabs (i) : |x i| = |z i| := by
    by_cases h : 0 ≤ A.adjugate 0 i <;> simp [x, h]
  have hprod (i) : A.adjugate 0 i * x i = z i * (cofactorSize A i : ℤ) := by
    by_cases h : 0 ≤ A.adjugate 0 i
    · simp [x, cofactorSize, h, abs_of_nonneg h, mul_comm]
    · simp [x, cofactorSize, h, abs_of_neg (lt_of_not_ge h), mul_comm]
  have hxker : (A.adjugate *ᵥ x) 0 = 0 := by
    change ∑ i, A.adjugate 0 i * x i = 0
    simpa only [hprod] using hrel
  obtain ⟨w, hw⟩ := exists_tail_of_adjugate_zero A hunit x hxker
  have hw0 : w = 0 := by
    by_contra hn
    obtain ⟨i, hi⟩ := hlong w hn
    rw [hw i, hxabs i] at hi
    exact (hz i).not_ge hi
  intro i
  have hxi : x i = 0 := by simpa [hw0] using (hw i).symm
  exact abs_eq_zero.mp (by rw [← hxabs i, hxi, abs_zero])

/-- A scaled unimodular approximation with eventually admissible last columns gives
positive integer weights with no nontrivial relation in the open dyadic box. -/
theorem box_of_approx (T : Matrix (Fin (d + 1)) (Fin d) ℝ) {ε : ℝ}
    (hzero : ∀ j, ∑ i, T i j = 0) (hdet : 0 < |(T.submatrix Fin.castSucc id).det|)
    (hsmall : |(T.submatrix Fin.castSucc id).det| < ε)
    (M : ℕ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (hunit : ∀ n, IsUnit (M n).det)
    (hconv : ∀ i j, Tendsto (fun n : ℕ => (M n i j.succ : ℝ) / 2 ^ n) atTop (𝓝 (T i j)))
    (hadm : ∀ᶠ n : ℕ in atTop, ∀ z : Fin d → ℤ, z ≠ 0 →
      ∃ i, 1 ≤ |∑ j, ((M n i j.succ : ℝ) / 2 ^ n) * (z j : ℝ)|) :
    ∃ (m N : ℕ) (b : Fin (d + 1) → ℕ), (∀ i, 0 < b i) ∧ (∀ i, b i ≤ N) ∧
      (∀ z : Fin (d + 1) → ℤ, (∀ i, |z i| < ((2 ^ m : ℕ) : ℤ)) →
        ∑ i, z i * (b i : ℤ) = 0 → ∀ i, z i = 0) ∧ (N : ℝ) ≤ ε * ((2 : ℝ) ^ m) ^ d := by
  obtain ⟨n, hn, ha⟩ := ((eventually_cofactor_bounds T hzero hdet hsmall M hconv).and hadm).exists
  obtain ⟨k, hk⟩ := Finite.exists_max (cofactorSize (M n))
  refine ⟨n, cofactorSize (M n) k, cofactorSize (M n), fun i => (hn i).1, hk, ?_, (hn k).2⟩
  exact cofactor_relation_free (M n) (2 ^ n) (hunit n) (tail_bound_of_scaled (M n) n ha)

end Erdos1.Transfer
