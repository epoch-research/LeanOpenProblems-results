import Submission.TransferPrimitive

/-! # Approximating a rational frame at binary scales

First round half the entries, double and add a shift. This gives an observation
determinant `D ≠ 0`. In a second limit use multiples of this *fixed* `D` for `t`.
Thus the saturated matrices `1 + t W`, normalized by powers of two, meet every
nonempty open set of rational matrices. -/

namespace Guarded.Transfer

open Filter Matrix Topology

variable {n : ℕ}

abbrev ratMat : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ :=
  (Int.castRingHom ℚ).mapMatrix

private theorem inv_dyadic : Tendsto (fun k : ℕ => ((2 : ℚ)^k)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℚ)))

/-- Signed dyadic rounding (including negative matrix entries). -/
private theorem round_dyadic (x : ℚ) :
    Tendsto (fun k : ℕ => (⌊x * (2 : ℚ)^k⌋ : ℚ) / (2 : ℚ)^k) atTop (𝓝 x) := by
  have hlo : Tendsto (fun k : ℕ => x - ((2 : ℚ)^k)⁻¹) atTop (𝓝 x) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub inv_dyadic
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro k
    rw [le_div_iff₀ (by positivity : 0 < (2 : ℚ)^k), sub_mul, inv_mul_cancel₀ (by positivity)]
    linarith [Int.lt_floor_add_one (x * (2 : ℚ)^k)]
  · intro k
    exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)

private def halfRound (B : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => ⌊(B i j / 2) * (2 : ℚ)^k⌋

private theorem shift_round_tendsto [NeZero n] (B : Matrix (Fin n) (Fin n) ℚ) :
    Tendsto (fun k : ℕ => ((2 : ℚ)^k)⁻¹ • ratMat (shift ℤ + (2 : ℤ) • halfRound B k))
      atTop (𝓝 B) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have h := (inv_dyadic.mul_const ((shift ℤ i j : ℤ) : ℚ)).add
    ((round_dyadic (B i j / 2)).const_mul 2)
  convert h using 1
  · funext k
    simp only [ratMat, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      halfRound, of_apply, div_eq_mul_inv]
    ring
  · ring_nf

/-- With `W` fixed, round the scale in multiples of its nonzero observation determinant. -/
private theorem rescale_tendsto (W : Matrix (Fin n) (Fin n) ℤ) (D : ℤ) (hd : D ≠ 0)
    (g : ℚ) :
    Tendsto (fun l : ℕ => ((2 : ℚ)^l)⁻¹ • ratMat
      (1 + (D * ⌊(g / D) * (2 : ℚ)^l⌋) • W)) atTop (𝓝 (g • ratMat W)) := by
  have h1 : Tendsto (fun l : ℕ => ((D * ⌊(g / D) * (2 : ℚ)^l⌋ : ℤ) : ℚ) / (2 : ℚ)^l)
      atTop (𝓝 g) := by
    have h := (round_dyadic (g / D)).const_mul (D : ℚ)
    have hd' : (D : ℚ) ≠ 0 := by exact_mod_cast hd
    rw [show (D : ℚ) * (g / D) = g by field_simp] at h
    simpa only [Int.cast_mul, mul_div_assoc] using h
  have h := (inv_dyadic.smul (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℚ)))).add
    (h1.smul (tendsto_const_nhds (x := ratMat W)))
  convert h using 1
  · funext l
    rw [map_add, map_one, map_scalar_matrix, smul_add, smul_smul]
    simp [div_eq_mul_inv, mul_comm]
  · simp

/-- A primitive integer approximation in any specified nonempty open set. -/
theorem exists_primitive_dyadic (p : Fin n) (s : Set (Matrix (Fin n) (Fin n) ℚ))
    (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ (l : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) (t : ℤ),
      0 < l ∧ (observe W p).det ∣ t ∧ ((2 : ℚ)^l)⁻¹ • ratMat (1 + t • W) ∈ s := by
  let := p.neZero
  obtain ⟨B, hB⟩ := hne
  obtain ⟨k, hk⟩ := ((shift_round_tendsto B).eventually_mem (hs.mem_nhds hB)).exists
  let W := shift ℤ + (2 : ℤ) • halfRound B k
  let D := (observe W p).det
  let g := ((2 : ℚ)^k)⁻¹
  have hD : D ≠ 0 := observe_shift_add_ne_zero p _
  obtain ⟨l, hl, hmem⟩ := ((eventually_gt_atTop 0).and
    ((rescale_tendsto W D hD g).eventually_mem (hs.mem_nhds hk))).exists
  exact ⟨l, W, D * ⌊g / D * (2 : ℚ)^l⌋, hl, dvd_mul_right _ _, hmem⟩

end Guarded.Transfer
