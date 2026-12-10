import Submission.FlowDefs

/-! Smith bases for the injective rectangular integer map.  The initial-segment
version of Smith normal form keeps all ambient and domain indices explicit. -/
namespace ErdosFlow

open Matrix Module

/-- A nonzero bottom determinant makes the rectangular map injective over ℤ. -/
theorem primitive_mulVec_injective {n : ℕ}
    (C : Matrix (Fin (n + 1)) (Fin n) ℤ) (hC : (lowerBlock C).det ≠ 0) :
    Function.Injective C.mulVec := by
  intro x y hxy
  apply Matrix.mulVec_injective_of_det_ne_zero hC
  funext i
  exact congrFun hxy i.succ

/-- Smith bases, with the image basis aligned with the first `n` ambient vectors. -/
theorem exists_primitive_smith_bases {n : ℕ}
    (C : Matrix (Fin (n + 1)) (Fin n) ℤ) (hC : Function.Injective C.mulVec) :
    ∃ (bM : Basis (Fin (n + 1)) ℤ (Fin (n + 1) → ℤ))
      (bD : Basis (Fin n) ℤ (Fin n → ℤ)) (a : Fin n → ℤ),
      ∀ j, C.mulVec (bD j) = a j • bM j.castSucc := by
  let f := C.mulVecLin
  have hf : Function.Injective f := hC
  let e := LinearEquiv.ofInjective f hf
  obtain ⟨r, s, hrs, bO, bN, a, hsnf⟩ :=
    (LinearMap.range f).exists_smith_normal_form_of_le
      (Pi.basisFun ℤ (Fin (n + 1))) ⊤ le_top
  let bM := bO.map (LinearEquiv.ofTop _ rfl)
  have hs : s = n + 1 := by
    have hb := Module.finrank_eq_card_basis bM
    simpa using hb.symm
  have hr : r = n := by
    have hb := Module.finrank_eq_card_basis bN
    rw [LinearMap.finrank_range_of_inj hf] at hb
    simpa using hb.symm
  subst r
  subst s
  refine ⟨bM, bN.map e.symm, a, ?_⟩
  intro j
  change f (e.symm (bN j)) = a j • bM j.castSucc
  dsimp only [e]
  rw [LinearEquiv.ofInjective_symm_apply]
  have hcast : Fin.castLE hrs j = j.castSucc := by ext; rfl
  simpa [bM, Basis.map_apply, hcast] using hsnf j

/-- A rectangular diagonal matrix occupying the first `n` rows. -/
def primitiveDiagonal {n : ℕ} (a : Fin n → ℤ) : Matrix (Fin (n + 1)) (Fin n) ℤ :=
  fun i j => if i = j.castSucc then a j else 0

/-- Integer unimodular changes of coordinates put the rectangular map in
Smith diagonal form, with no change to its full column lattice. -/
theorem exists_primitive_smith_matrices {n : ℕ}
    (C : Matrix (Fin (n + 1)) (Fin n) ℤ) (hC : Function.Injective C.mulVec) :
    ∃ (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
      (V : Matrix (Fin n) (Fin n) ℤ) (a : Fin n → ℤ),
      IsUnit U.det ∧ IsUnit V.det ∧ U * C * V = primitiveDiagonal a := by
  obtain ⟨bM, bD, a, hsnf⟩ := exists_primitive_smith_bases C hC
  let U := LinearMap.toMatrix' bM.equivFun.toLinearMap
  let V := LinearMap.toMatrix' bD.equivFun.symm.toLinearMap
  refine ⟨U, V, a, ?_, ?_, ?_⟩
  · simpa [U] using bM.equivFun.isUnit_det
      (Pi.basisFun ℤ (Fin (n + 1))) (Pi.basisFun ℤ (Fin (n + 1)))
  · simpa [V] using bD.equivFun.symm.isUnit_det
      (Pi.basisFun ℤ (Fin n)) (Pi.basisFun ℤ (Fin n))
  · have hV : ∀ j, V.mulVec (Pi.single j 1) = bD j := by
      intro j
      rw [LinearMap.toMatrix'_mulVec]
      change bD.equivFun.symm (Pi.single j 1) = bD j
      apply bD.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext k
      simp only [Basis.equivFun_self, Pi.single_apply, eq_comm]
    ext i j
    calc
      (U * C * V) i j = ((U * C * V).mulVec (Pi.single j 1)) i := by simp
      _ = (U.mulVec (C.mulVec (V.mulVec (Pi.single j 1)))) i := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (bM.equivFun (a j • bM j.castSucc)) i := by
        rw [hV, hsnf, LinearMap.toMatrix'_mulVec]
        rfl
      _ = primitiveDiagonal a i j := by
        rw [map_smul]
        simp only [Pi.smul_apply, Basis.equivFun_self, smul_eq_mul, primitiveDiagonal]
        by_cases hij : i = j.castSucc <;> simp [hij, eq_comm]

end ErdosFlow
