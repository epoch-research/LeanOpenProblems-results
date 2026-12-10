import Submission.RectDefs

/-! # Size of normals of integral approximations -/

namespace E1

open Matrix Filter
open scoped Topology

/-- Only row `i` contributes to the expansion along the first column. -/
private lemma normal_minor {R : Type*} [CommRing R] {d : ℕ}
    (B : Matrix (Fin (d+1)) (Fin d) R) (i : Fin (d+1)) :
    normal B i = (-1 : R) ^ (i : ℕ) * (B.submatrix i.succAbove id).det := by
  have expand (v : Fin (d+1) → R) : (aug v B).det =
      ∑ j : Fin (d+1), (-1 : R) ^ (j : ℕ) * v j * (B.submatrix j.succAbove id).det :=
    Matrix.det_succ_column_zero _
  simp [normal, expand, Pi.single_apply, mul_ite, ite_mul]

private lemma normal_smul {R : Type*} [CommRing R] {d : ℕ} (r : R)
    (B : Matrix (Fin (d+1)) (Fin d) R) (i : Fin (d+1)) :
    normal (r • B) i = r ^ d * normal B i := by
  rw [normal_minor, normal_minor]
  change _ * (r • B.submatrix i.succAbove id).det = _
  rw [Matrix.det_smul, Fintype.card_fin, mul_left_comm]

private lemma normal_map {R S : Type*} [CommRing R] [CommRing S] {d : ℕ} (f : R →+* S)
    (B : Matrix (Fin (d+1)) (Fin d) R) (i : Fin (d+1)) :
    normal (B.map f) i = f (normal B i) := by
  simp only [normal_minor, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  rfl

private lemma continuous_normal {d : ℕ} (i : Fin (d+1)) :
    Continuous (fun B : Matrix (Fin (d+1)) (Fin d) ℝ => normal B i) := by
  simp only [normal_minor]
  exact continuous_const.mul ((continuous_id.matrix_submatrix i.succAbove id).matrix_det)

/-- Natural division is the floor of real division; its rounding error and the fixed offset
both disappear after normalization by `n`. -/
private lemma tendsto_scale (q H : ℕ) :
    Tendsto (fun n : ℕ => ((n / q + H + 1 : ℕ) : ℝ) / n) atTop (𝓝 (q : ℝ)⁻¹) := by
  have hdiv : Tendsto (fun n : ℕ => ((n / q : ℕ) : ℝ) / n) atTop (𝓝 (q : ℝ)⁻¹) := by
    simpa only [Function.comp_def, mul_comm (q : ℝ)⁻¹, ← div_eq_mul_inv, Nat.floor_div_natCast,
      Nat.floor_natCast] using
      (tendsto_nat_floor_mul_div_atTop (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) q))).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero, ← add_assoc] using hdiv.add
    (tendsto_const_div_atTop_nhds_zero_nat ((H : ℝ) + 1))

/-- A strict bound on the normal of `T` persists for the normalized integral approximations. -/
theorem approx_size {d : ℕ} (T : Matrix (Fin (d+1)) (Fin d) ℚ)
    (A F : Matrix (Fin (d+1)) (Fin d) ℤ) (q H : ℕ) (hq : 0 < q)
    (hA : ∀ i j, (A i j : ℚ) = (q : ℚ) * T i j) {C : ℝ}
    (hn : ∀ i, |(normal (R := ℚ) T i : ℝ)| < C) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ i : Fin (d+1),
      (|normal (R := ℤ) (((2^k / q + H + 1) : ℕ) • A + F) i| : ℝ) < C * 2^(k*d) := by
  let B (n : ℕ) := (n / q + H + 1) • A + F
  let U (n : ℕ) := (n : ℝ)⁻¹ • (B n).map (Int.castRingHom ℝ)
  let T' := T.map (Rat.castHom ℝ)
  have hU : Tendsto U atTop (𝓝 T') := by
    have hA' : (q : ℝ)⁻¹ • A.map (Int.castRingHom ℝ) = T' := by
      ext i j
      change (q : ℝ)⁻¹ * (A i j : ℝ) = (T i j : ℝ)
      rw [← Rat.cast_intCast, hA, Rat.cast_mul, Rat.cast_natCast,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hq.ne')]
    have h := ((tendsto_scale q H).smul_const (A.map (Int.castRingHom ℝ))).add
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (F.map (Int.castRingHom ℝ)))
    rw [zero_smul, add_zero, hA'] at h
    refine h.congr fun n => ?_
    ext i j
    simp only [U, B, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom,
      smul_eq_mul, nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, div_eq_mul_inv]
    ring
  apply eventually_all.mpr
  intro i
  have hlim : Tendsto (fun k : ℕ => normal (U (2^k)) i) atTop (𝓝 (normal T' i)) :=
    ((continuous_normal i).tendsto T').comp (hU.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))))
  have hstrict : |normal T' i| < C := by
    rw [normal_map (Rat.castHom ℝ) T i]
    exact hn i
  filter_upwards [hlim.abs.eventually_lt_const hstrict] with k hk
  simp only [U, normal_smul, normal_map] at hk
  apply (div_lt_iff₀ (show 0 < (2 : ℝ) ^ (k * d) by positivity)).mp
  simpa only [B, Int.coe_castRingHom, Nat.cast_pow, Nat.cast_ofNat, inv_pow, ← pow_mul, abs_mul, abs_inv, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv, mul_comm] using hk

end E1
