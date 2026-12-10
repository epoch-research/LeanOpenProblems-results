import FormalConjecturesUtil

/-! # Positive diagonal bases for rational column lattices -/

namespace Erdos1.SNF

open Module

private theorem integer_smith {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (hB : B.det ≠ 0) :
    ∃ (U V : Matrix (Fin d) (Fin d) ℤ) (t : Fin d → ℤ),
      IsUnit U.det ∧ IsUnit V.det ∧ (∀ i, 0 < t i) ∧ B * V = U * Matrix.diagonal t := by
  classical
  let std := Pi.basisFun ℤ (Fin d)
  have hinj : Function.Injective B.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero hB
  let e := LinearEquiv.ofInjective B.mulVecLin hinj
  obtain ⟨b, a, c, hc⟩ := (LinearMap.range B.mulVecLin).exists_smith_normal_form_of_rank_eq
    std e.finrank_eq.symm
  have ha (j : Fin d) : a j ≠ 0 := by
    intro hj
    apply c.ne_zero j
    exact Subtype.ext (by simp [hc, hj])
  -- Normalize the Smith coefficients by changing signs in the basis of the range,
  -- then pull that basis back to the source of `B`.
  let v := (c.unitsSMul (fun j => normUnit (a j))).map e.symm
  have hcol (j : Fin d) : B.mulVecLin (v j) = |a j| • b j := by
    simp only [v, e, Basis.map_apply, LinearEquiv.ofInjective_symm_apply, Basis.unitsSMul_apply,
      Units.smul_def, Submodule.coe_smul_of_tower, hc, smul_smul, Int.abs_eq_normalize,
      normalize_apply]
    rw [mul_comm]
  refine ⟨std.toMatrix b, std.toMatrix v, fun j => |a j|, std.isUnit_det b, std.isUnit_det v,
    fun j => abs_pos.mpr (ha j), ?_⟩
  ext i j
  rw [Matrix.mul_diagonal]
  change B.mulVecLin (v j) i = b j i * |a j|
  simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun (hcol j) i

/-- A nonsingular rational matrix admits a positive diagonal lattice basis in unimodular
integer coordinates. The unimodular right factor changes the basis of the source lattice. -/
theorem projected_smith {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hA : A.det ≠ 0) :
    ∃ (U V : Matrix (Fin d) (Fin d) ℤ) (s : Fin d → ℚ),
      IsUnit U.det ∧ IsUnit V.det ∧ (∀ i, 0 < s i) ∧
        A * V.map (fun x : ℤ => (x : ℚ)) =
          U.map (fun x : ℤ => (x : ℚ)) * Matrix.diagonal s := by
  classical
  have hn : A.num.det ≠ 0 := by
    intro h
    apply hA
    calc
      A.det = ((A.den : ℚ)⁻¹ • A.num.map (fun x : ℤ => (x : ℚ))).det :=
        congrArg Matrix.det A.inv_denom_smul_num.symm
      _ = 0 := by rw [Matrix.det_smul, ← Int.cast_det, h, Int.cast_zero, mul_zero]
  obtain ⟨U, V, t, hU, hV, ht, hUV⟩ := integer_smith A.num hn
  have hd : (0 : ℚ) < A.den := by exact_mod_cast Nat.pos_of_ne_zero A.den_ne_zero
  refine ⟨U, V, fun i => (t i : ℚ) / A.den, hU, hV, fun i => div_pos (Int.cast_pos.mpr (ht i)) hd,
    ?_⟩
  calc
    A * V.map (fun x : ℤ => (x : ℚ)) =
        (A.den : ℚ)⁻¹ • (A.num * V).map (fun x : ℤ => (x : ℚ)) := by
      rw [Matrix.map_mul_intCast, ← Matrix.smul_mul, A.inv_denom_smul_num]
    _ = (A.den : ℚ)⁻¹ • (U * Matrix.diagonal t).map (fun x : ℤ => (x : ℚ)) := by rw [hUV]
    _ = _ := by
      rw [Matrix.map_mul_intCast, Matrix.diagonal_map Int.cast_zero]
      ext i j
      simp [smul_eq_mul, div_eq_inv_mul, mul_left_comm]

end Erdos1.SNF
