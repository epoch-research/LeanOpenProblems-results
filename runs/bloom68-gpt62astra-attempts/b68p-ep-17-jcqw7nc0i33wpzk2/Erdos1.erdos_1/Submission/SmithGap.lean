import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

namespace E1

open scoped BigOperators Matrix

/-- Put the image lattice of `H` in Smith coordinates, preserving its determinant
and its gap for vectors with small entries and small coordinate sum. -/
theorem smith_gap {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ) (hH : H.det ≠ 0)
    (hG : ∀ z : Fin m → ℤ, (∀ i, |(H *ᵥ z) i| ≤ 1) → |∑ i, (H *ᵥ z) i| ≤ 1 → z = 0) :
    ∃ (U : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ)) (d : Fin m → ℤ),
      (∀ i, d i ≠ 0) ∧ |(∏ i, d i : ℤ)| = |H.det| ∧
      (∀ z : Fin m → ℤ, (∀ i, |U (fun j => d j * z j) i| ≤ 1) →
        |∑ i, U (fun j => d j * z j) i| ≤ 1 → z = 0) := by
  classical
  let N := LinearMap.range H.mulVecLin
  let e : (Fin m → ℤ) ≃ₗ[ℤ] N :=
    LinearEquiv.ofInjective H.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hH)
  have hr : Module.finrank ℤ N = Module.finrank ℤ (Fin m → ℤ) := e.symm.finrank_eq
  let b := Pi.basisFun ℤ (Fin m)
  let B := Submodule.smithNormalFormTopBasis b hr
  let d := Submodule.smithNormalFormCoeffs b hr
  have hd : ∀ i, d i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b hr
  refine ⟨B.equivFun.symm, d, hd, ?_, ?_⟩
  · -- The quotient index computes both absolute determinants.
    have hc : H.det.natAbs = Nat.card ((Fin m → ℤ) ⧸ N) := by
      rw [← LinearMap.det_toLin']
      exact N.natAbs_det_equiv e
    have hp : (∏ i, d i).natAbs = H.det.natAbs := calc
      (∏ i, d i).natAbs = ∏ i, (d i).natAbs := map_prod Int.natAbsHom d Finset.univ
      _ = Nat.card ((Fin m → ℤ) ⧸ N) := by
        rw [Nat.card_congr (N.quotientEquivPiZMod b hr).toEquiv, Nat.card_pi]
        simp only [Nat.card_zmod, d]
      _ = H.det.natAbs := hc.symm
    simpa only [Int.natCast_natAbs] using congrArg (fun n : ℕ => (n : ℤ)) hp
  · intro z hz hsum
    -- Each scaled top basis vector is a bottom basis vector, hence lies in the image.
    have hi (i : Fin m) : d i • B i ∈ N := by
      simpa only [Submodule.smithNormalFormBotBasis_def] using
        (Submodule.smithNormalFormBotBasis b hr i).property
    have hx : B.equivFun.symm (fun i => d i * z i) ∈ N := by
      rw [B.equivFun_symm_apply]
      apply N.sum_mem
      intro i _
      rw [mul_comm, mul_smul]
      exact N.smul_mem (z i) (hi i)
    obtain ⟨w, hw⟩ := hx
    change H *ᵥ w = _ at hw
    have hw0 := hG w (by rwa [hw]) (by rwa [hw])
    rw [hw0, Matrix.mulVec_zero] at hw
    have hdz := B.equivFun.symm.map_eq_zero_iff.mp hw.symm
    funext i
    exact (mul_eq_zero.mp (congrFun hdz i)).resolve_left (hd i)

end E1
