import Submission.FrameDefs

/-!
# Saturating a rectangular integer matrix

Smith coordinates put the images of the domain basis vectors on the first `n`
coordinate axes. The perturbation sends these vectors to the *next* axes, so
after adjoining the zeroth basis vector the resulting frame is unitriangular.
-/

namespace Pivot

open Matrix Module

/-- Smith coordinates for the rectangular map, with the last ambient coordinate unused. -/
private theorem sat_smith {n : ℕ} (C : Matrix (Fin (n+1)) (Fin n) ℤ)
    (hc : Function.Injective C.mulVec) :
    ∃ (b : Basis (Fin (n+1)) ℤ (Fin (n+1) → ℤ)) (d : Basis (Fin n) ℤ (Fin n → ℤ))
      (a : Fin n → ℤ), ∀ j, C.mulVec (d j) = a j • b j.castSucc := by
  classical
  let L : (Fin n → ℤ) →ₗ[ℤ] (Fin (n+1) → ℤ) := C.toLin'
  let er := LinearEquiv.ofInjective L (show Function.Injective L from hc)
  let et := LinearEquiv.ofTop (⊤ : Submodule ℤ (Fin (n+1) → ℤ)) rfl
  obtain ⟨p, q, hpq, bO, bN, a, h⟩ := Submodule.exists_smith_normal_form_of_le
    (Pi.basisFun ℤ (Fin (n+1))) (LinearMap.range L) ⊤ le_top
  have hp : p = n := by
    simpa using card_eq_of_linearEquiv ℤ (bN.equivFun.symm.trans er.symm)
  have hq : q = n + 1 := by
    simpa using card_eq_of_linearEquiv ℤ (bO.equivFun.symm.trans et)
  subst p
  subst q
  refine ⟨bO.map et, bN.map er.symm, a, fun j ↦ ?_⟩
  change L (er.symm (bN j)) = a j • (bO j.castSucc : Fin (n+1) → ℤ)
  exact (LinearEquiv.ofInjective_symm_apply L (bN j)).trans (h j)

private theorem sat_frame_tail {n : ℕ} (v : Fin (n+1) → ℤ) (B : Matrix (Fin (n+1)) (Fin n) ℤ)
    (x : Fin n → ℤ) : (frame v B).mulVec (Fin.cons 0 x) = B.mulVec x := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Complete all integer multiples of an injective rectangular matrix to unimodular frames
using one fixed first column and one fixed perturbation. -/
theorem saturate {n : ℕ} (C : Matrix (Fin (n+1)) (Fin n) ℤ) (hc : Function.Injective C.mulVec) :
    ∃ (v : Fin (n+1) → ℤ) (E : Matrix (Fin (n+1)) (Fin n) ℤ), ∀ k : ℤ,
      IsUnit (Pivot.frame v (k • C + E)).det := by
  classical
  obtain ⟨b, d, a, h⟩ := sat_smith C hc
  let E : Matrix (Fin (n+1)) (Fin n) ℤ := (d.constr ℤ (fun j ↦ b j.succ)).toMatrix'
  have hE (j : Fin n) : E.mulVec (d j) = b j.succ := by
    simp [E, LinearMap.toMatrix'_mulVec]
  refine ⟨b 0, E, fun k ↦ ?_⟩
  let F := frame (b 0) (k • C + E)
  let A := b.equivFun.toLinearMap.toMatrix'
  let Q : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    frame (Pi.single 0 1) (fun i j ↦ Fin.cons (α := fun _ : Fin (n+1) ↦ ℤ) 0 (d j) i)
  let T := A * (F * Q)
  have entry (i j : Fin (n+1)) : T i j = b.equivFun (F.mulVec (Q.col j)) i := by
    change (b.equivFun.toLinearMap.toMatrix'.mulVec (F.mulVec (Q.col j))) i = _
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have h0 (i : Fin (n+1)) : T i 0 = if 0 = i then 1 else 0 := by
    rw [entry]
    change b.equivFun (F.mulVec (Pi.single 0 1)) i = _
    rw [Matrix.mulVec_single_one]
    exact b.equivFun_self 0 i
  have hs (i : Fin (n+1)) (j : Fin n) : T i j.succ =
      k * (a j * (if j.castSucc = i then 1 else 0)) + (if j.succ = i then 1 else 0) := by
    rw [entry]
    change b.equivFun ((frame (b 0) (k • C + E)).mulVec (Fin.cons 0 (d j))) i = _
    rw [sat_frame_tail, Matrix.add_mulVec, Matrix.smul_mulVec, h, hE]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Basis.equivFun_self]
  have ht : T.IsUpperTriangular := by
    intro i j
    refine Fin.cases ?_ (fun l ↦ ?_) j
    · intro hi
      change 0 < i at hi
      simp [h0, hi.ne]
    · intro hi
      change l.succ < i at hi
      have hlt : l.castSucc < i := lt_trans Fin.castSucc_lt_succ hi
      simp [hs, hlt.ne, hi.ne]
  have hd (i : Fin (n+1)) : T i i = 1 := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [h0]
    · simp [hs, (Fin.castSucc_lt_succ (i := j)).ne]
  have hu : IsUnit T.det := by
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [hd]
  change IsUnit (A * (F * Q)).det at hu
  simp only [Matrix.det_mul, IsUnit.mul_iff] at hu
  exact hu.2.1

end Pivot
