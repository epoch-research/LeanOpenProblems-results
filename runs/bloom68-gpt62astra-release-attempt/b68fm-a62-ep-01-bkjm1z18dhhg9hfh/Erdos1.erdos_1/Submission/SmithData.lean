import FormalConjecturesUtil

/-! # Smith normal form data for full-rank integer lattices -/

namespace HaarCube

open Matrix

/-- Smith coordinates for the image lattice of a nonsingular integer matrix. -/
theorem smith_data {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.det ≠ 0) :
    ∃ (U : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) (r : Fin n → ℕ),
      (∀ i, 0 < r i) ∧ (∏ i, r i) = M.det.natAbs ∧
        ∀ z : Fin n → ℤ, ∃ v : Fin n → ℤ, M *ᵥ v = U (fun i => (r i : ℤ) * z i) := by
  classical
  let N := LinearMap.range M.mulVecLin
  let e : (Fin n → ℤ) ≃ₗ[ℤ] N :=
    LinearEquiv.ofInjective M.mulVecLin (mulVec_injective_of_det_ne_zero hM)
  obtain ⟨b, a, c, hc⟩ := Submodule.exists_smith_normal_form_of_rank_eq
    (Pi.basisFun ℤ (Fin n)) e.symm.finrank_eq
  refine ⟨b.equivFun.symm, fun i => (a i).natAbs, ?_, ?_, ?_⟩
  · intro i
    apply Int.natAbs_pos.mpr
    intro hi
    apply c.ne_zero i
    apply Subtype.ext
    simpa [hi] using hc i
  · -- Compute the index of N in two ways: in Smith bases and using M itself.
    calc
      ∏ i, (a i).natAbs = (∏ i, a i).natAbs := (map_prod Int.natAbsHom a Finset.univ).symm
      _ = (b.det (fun i => (c i : Fin n → ℤ))).natAbs := by
        simp_rw [hc]
        rw [AlternatingMap.map_smul_univ, b.det_self, smul_eq_mul, mul_one]
      _ = Nat.card ((Fin n → ℤ) ⧸ N) := Submodule.natAbs_det_basis_change b N c
      _ = (LinearMap.det (Matrix.toLin' M)).natAbs := (N.natAbs_det_equiv e).symm
      _ = M.det.natAbs := by rw [LinearMap.det_toLin']
  · intro z
    change b.equivFun.symm (fun i => ((a i).natAbs : ℤ) * z i) ∈ N
    refine c.mem_submodule_iff'.2 ⟨fun i => z i * (a i).sign, ?_⟩
    rw [b.equivFun_symm_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc i, ← mul_smul, mul_assoc, Int.sign_mul_self, mul_comm (z i)]

end HaarCube
