import FormalConjecturesUtil

/-! # Positive diagonalization of full-rank integer matrices -/

namespace E1Counter

theorem exists_smith (L : ℕ) (B : Matrix (Fin L) (Fin L) ℤ) (hB : B.det ≠ 0) :
    ∃ (U V : Matrix (Fin L) (Fin L) ℤ) (d : Fin L → ℕ),
      IsUnit U.det ∧ IsUnit V.det ∧ (∀ i, 0 < d i) ∧
        U * B * V = Matrix.diagonal (fun i => (d i : ℤ)) := by
  classical
  let f := Matrix.toLin' B
  let std := Pi.basisFun ℤ (Fin L)
  have hf : Function.Injective f := Matrix.mulVec_injective_of_det_ne_zero hB
  obtain ⟨c, a, b, hab⟩ := Submodule.exists_smith_normal_form_of_rank_eq std
    (LinearMap.finrank_range_of_inj (f := f) hf)
  have ha (i : Fin L) : a i ≠ 0 := by
    intro hi
    apply b.ne_zero i
    apply Subtype.ext
    simpa [hi] using hab i
  have hs (i : Fin L) : IsUnit (a i).sign :=
    Int.isUnit_iff_natAbs_eq.mpr (Int.natAbs_sign_of_ne_zero (ha i))
  let dom := (b.map (LinearEquiv.ofInjective f hf).symm).isUnitSMul hs
  have hcol (i : Fin L) : f (dom i) = ((a i).natAbs : ℤ) • c i := by
    simp only [dom, Module.Basis.isUnitSMul_apply, Module.Basis.map_apply, map_smul,
      LinearEquiv.ofInjective_symm_apply, hab, ← mul_smul, Int.sign_mul_self]
  refine ⟨c.toMatrix std, std.toMatrix dom, fun i => (a i).natAbs,
    c.isUnit_det std, std.isUnit_det dom, fun i => Int.natAbs_pos.mpr (ha i), ?_⟩
  calc
    c.toMatrix std * B * std.toMatrix dom = LinearMap.toMatrix dom c f := by
      simpa only [std, f, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] using
        basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix dom std c std f
    _ = _ := by
      ext i j
      rw [LinearMap.toMatrix_apply, hcol, map_smul, c.repr_self]
      by_cases hij : i = j <;> simp [hij]

end E1Counter
