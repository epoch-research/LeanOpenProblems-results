import FormalConjecturesUtil

/-!
# Descent of an exact columnwise reprojection
-/

namespace Erdos101.RayMatrixDescent

variable {R I : Type*} [Fintype R] [DecidableEq R]

section Extension

variable {F K : Type*} [Field F] [Infinite F] [Field K] [Algebra F K]

theorem exists_linearMap_isUnit (A : Matrix R R K) (hA : IsUnit A) :
    ∃ φ : K →ₗ[F] F, IsUnit (A.map φ) := by
  classical
  let ι := Module.Free.ChooseBasisIndex F K
  let b := Module.Free.chooseBasis F K
  let L : K →ₗ[F] MvPolynomial ι F := b.constr F MvPolynomial.X
  let ev : MvPolynomial ι F →ₐ[F] K := MvPolynomial.aeval b
  have hev : ev.toLinearMap.comp L = LinearMap.id := by
    apply b.ext
    intro t
    simp [ev, L]
  let P := A.map L
  have hPA : ev.mapMatrix P = A := by
    ext j r
    exact LinearMap.congr_fun hev (A j r)
  have hP : P.det ≠ 0 := by
    intro hz
    have he := ev.map_det P
    rw [hz, map_zero, hPA] at he
    exact (A.isUnit_iff_isUnit_det.mp hA).ne_zero he.symm
  obtain ⟨x, hx⟩ : ∃ x : ι → F, MvPolynomial.eval x P.det ≠ 0 := by
    by_contra! h
    exact hP (MvPolynomial.funext fun x ↦ by simpa only [map_zero] using h x)
  refine ⟨(MvPolynomial.aeval x).toLinearMap.comp L, (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 ?_)⟩
  rw [(MvPolynomial.eval x).map_det] at hx
  exact hx

theorem exists_reprojection (q w : Matrix R I F) (A : Matrix R R K) (c : I → K)
    (hA : IsUnit A) (hc : ∀ i, c i ≠ 0)
    (h : ∀ j i, c i * (A * q.map (algebraMap F K)) j i = algebraMap F K (w j i)) :
    ∃ (B : Matrix R R F) (d : I → F), IsUnit B ∧ (∀ i, d i ≠ 0) ∧
      ∀ j i, d i * (B * q) j i = w j i := by
  classical
  obtain ⟨φ, hB⟩ := exists_linearMap_isUnit (F := F) A hA
  let B := A.map φ
  have hmul (a : K) (t : F) : φ (a * algebraMap F K t) = φ a * t := by
    rw [mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hrel (j : R) (i : I) : (B * q) j i = φ ((c i)⁻¹) * w j i := by
    have he := (eq_inv_mul_iff_mul_eq₀ (hc i)).2 (h j i)
    simpa only [B, Matrix.mul_apply, Matrix.map_apply, map_sum, hmul] using congrArg φ he
  have hcol (i : I) : ∃ d : F, d ≠ 0 ∧ ∀ j, d * (B * q) j i = w j i := by
    by_cases hz : q.col i = 0
    · 
      have hzero (r : R) : q r i = 0 := congrFun hz r
      refine ⟨1, one_ne_zero, fun j ↦ ?_⟩
      apply (algebraMap F K).injective
      rw [← h j i]
      simp [Matrix.mul_apply, hzero]
    · have hn : φ ((c i)⁻¹) ≠ 0 := by
        intro hφ
        apply hz
        apply Matrix.mulVec_injective_of_isUnit hB
        rw [Matrix.mulVec_zero]
        funext j
        change (B * q) j i = 0
        rw [hrel, hφ, zero_mul]
      exact ⟨_, inv_ne_zero hn, fun j ↦ by rw [hrel, inv_mul_cancel_left₀ hn]⟩
  choose d hd he using hcol
  exact ⟨B, d, hB, hd, fun j i ↦ he i j⟩

end Extension

variable {K : Type*} [Field K] [CharZero K]

theorem exists_reprojection_mem (F : IntermediateField ℚ K) (q w : Matrix R I K)
    (hq : ∀ j i, q j i ∈ F) (hw : ∀ j i, w j i ∈ F)
    (A : Matrix R R K) (c : I → K) (hA : IsUnit A) (hc : ∀ i, c i ≠ 0)
    (h : ∀ j i, c i * (A * q) j i = w j i) :
    ∃ (B : Matrix R R K) (d : I → K), IsUnit B ∧ (∀ j r, B j r ∈ F) ∧
      (∀ i, d i ∈ F) ∧ (∀ i, d i ≠ 0) ∧ ∀ j i, d i * (B * q) j i = w j i := by
  let qF : Matrix R I F := Matrix.of fun j i ↦ ⟨q j i, hq j i⟩
  let wF : Matrix R I F := Matrix.of fun j i ↦ ⟨w j i, hw j i⟩
  obtain ⟨B, d, hB, hd, he⟩ := exists_reprojection qF wF A c hA hc h
  let f := algebraMap F K
  refine ⟨B.map f, fun i ↦ f (d i), hB.map f.mapMatrix, fun j r ↦ (B j r).property,
    fun i ↦ (d i).property, fun i ↦ (map_ne_zero f).2 (hd i), fun j i ↦ ?_⟩
  change f (d i) * (B.map f * qF.map f) j i = f (wF j i)
  rw [← Matrix.map_mul, Matrix.map_apply, ← map_mul, he j i]

end Erdos101.RayMatrixDescent
