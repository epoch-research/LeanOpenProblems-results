import Submission.Proof.Work.DiagonalFrame

/-! # A rigid section for a symmetric bilinear form

Inside `U` we enlarge a nondegenerate Gram span `S` by `c` directions to obtain `W`.
Coordinates on `W ⧸ S` give a surjection on `W` with the prescribed kernel, and it can
be extended to the ambient space. Only `U` needs to be finite-dimensional.
-/

namespace Erdos1083.RigidSectionFrame

open Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Adjoin `c` independent directions to `S`, staying within `U`. -/
theorem enlarge {S U : Submodule K V} [FiniteDimensional K U] (hSU : S ≤ U)
    {c : ℕ} (hc : c + finrank K S ≤ finrank K U) :
    ∃ W : Submodule K V, S ≤ W ∧ W ≤ U ∧ finrank K W = c + finrank K S := by
  induction c with
  | zero => exact ⟨S, le_rfl, hSU, (Nat.zero_add _).symm⟩
  | succ c ih =>
    obtain ⟨T, hST, hTU, hT⟩ := ih (by omega)
    have : FiniteDimensional K T := finiteDimensional_of_le hTU
    have hUT : ¬ U ≤ T := by
      intro h
      have := finrank_mono h
      omega
    obtain ⟨x, hxU, hxT⟩ := SetLike.not_le_iff_exists.mp hUT
    have hx₀ : x ≠ 0 := by rintro rfl; exact hxT T.zero_mem
    have d := finrank_sup_add_finrank_inf_eq T (K ∙ x)
    rw [(disjoint_span_singleton_of_notMem hxT).eq_bot, finrank_bot, add_zero,
      finrank_span_singleton hx₀, hT] at d
    exact ⟨T ⊔ K ∙ x, hST.trans le_sup_left,
      sup_le hTU ((span_singleton_le_iff_mem ..).mpr hxU), by omega⟩

/-- There is a subspace `W ≤ U` of dimension `c + m` with an ambient map onto `Fin c → K`
whose restriction to `W` is surjective and has nondegenerate kernel for `B.restrict W`.
Here `m` is the smaller of `dim U - c` and the rank of `B.restrict U`. -/
theorem exists_frame [Invertible (2 : K)] (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (U : Submodule K V) [FiniteDimensional K U] {c : ℕ} (hc : c ≤ finrank K U) :
    ∃ W ≤ U, ∃ h : V →ₗ[K] (Fin c → K),
      finrank K W = c + min (finrank K U - c) (finrank K (LinearMap.range (B.restrict U))) ∧
      Function.Surjective (h.domRestrict W) ∧
      ((B.restrict W).restrict (LinearMap.ker (h.domRestrict W))).Nondegenerate := by
  classical
  let m := min (finrank K U - c) (finrank K (LinearMap.range (B.restrict U)))
  obtain ⟨v, hvU, hdet, hv⟩ := DiagonalFrame.exists_frame_in B hB U (m := m) (min_le_right ..)
  let S := span K (Set.range v)
  have hSU : S ≤ U := span_le.mpr (Set.range_subset_iff.mpr hvU)
  have hS : finrank K S = m := (finrank_span_eq_card hv).trans (Fintype.card_fin _)
  have hnd : (B.restrict S).Nondegenerate := by
    apply (B.restrict S).nondegenerate_of_det_ne_zero (Basis.span hv)
    have hg : LinearMap.BilinForm.toMatrix (Basis.span hv) (B.restrict S) =
        Matrix.of fun i j ↦ B (v i) (v j) := by
      ext i j
      simp only [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply,
        LinearMap.domRestrict_apply, Basis.coe_span_apply, Matrix.of_apply]
    rwa [hg]
  obtain ⟨W, hSW, hWU, hW⟩ := enlarge hSU (c := c) (by rw [hS]; dsimp only [m]; omega)
  have : FiniteDimensional K W := finiteDimensional_of_le hWU
  -- View `S` inside `W`, and take coordinates on the c-dimensional quotient.
  let T := S.submoduleOf W
  let i : T ≃ₗ[K] S := submoduleOfEquivOfLe hSW
  let e : (W ⧸ T) ≃ₗ[K] (Fin c → K) := LinearEquiv.ofFinrankEq _ _ (by
    rw [T.finrank_quotient, i.finrank_eq, hW, finrank_fin_fun, Nat.add_sub_cancel])
  obtain ⟨h, hh⟩ := (e.toLinearMap.comp T.mkQ).exists_extend
  change h.domRestrict W = _ at hh
  refine ⟨W, hWU, h, hW.trans (congrArg (c + ·) hS), ?_⟩
  rw [hh, LinearEquiv.ker_comp, Submodule.ker_mkQ]
  exact ⟨e.surjective.comp T.mkQ_surjective, LinearMap.BilinForm.Nondegenerate.congr i.symm hnd⟩

end Erdos1083.RigidSectionFrame
