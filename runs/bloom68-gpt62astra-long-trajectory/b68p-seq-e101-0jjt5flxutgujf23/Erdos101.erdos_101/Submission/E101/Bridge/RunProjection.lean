import Submission.E101.Weld.ArithmeticRows

/-! # Rational placements of a finite projective sublist

If a common ambient change of basis carries specified K-vectors to specified
K-rays, a K-change of basis can do so as well. Specialize a K-linear
functional on the ambient entries, avoiding the determinant-zero locus.
This also handles arbitrary rank-deficient lists; no projective frame is
needed. The chosen matrix need not be a scalar multiple of the ambient one. -/
namespace E101.Bridge.Run
open Weld Weld.Local Matrix Module Finset
open scoped Classical
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Infinite K] {m : ℕ}

/-- Coefficientwise K-linear extraction which preserves nonsingularity of
a specified ambient matrix. The basis may be infinite: the determinant
is an ordinary finitely supported polynomial. -/
theorem linear_extraction (M : (Mat m L)ˣ) : ∃ f : L →ₗ[K] K, IsUnit ((M:Mat m L).map f) := by
  let b := Module.Free.chooseBasis K L
  let A := MvPolynomial (Module.Free.ChooseBasisIndex K L) K
  let lin : L →ₗ[K] A := b.constr K MvPolynomial.X
  let back : A →ₐ[K] L := MvPolynomial.aeval b
  have ident : back.toLinearMap.comp lin = LinearMap.id := b.ext fun i => by
    simp [lin,back]; exact MvPolynomial.aeval_X (R := K) (⇑b) i
  let P := (M:Mat m L).map lin
  have ok : back.toRingHom.mapMatrix P = (M:Mat m L) := Matrix.ext fun i j => LinearMap.congr_fun ident _
  have nz : P.det ≠ 0 := by
    intro he; apply ((isUnit_iff_isUnit_det _).mp M.isUnit).ne_zero
    rw [← ok,← RingHom.map_det,he,map_zero]
  obtain ⟨v,hv⟩ : ∃ v, MvPolynomial.eval v P.det ≠ 0 := by
    by_contra! h; exact nz (MvPolynomial.funext (fun v => by rw [h,map_zero]))
  let ev : A →ₐ[K] K := MvPolynomial.aeval v
  refine ⟨ev.toLinearMap.comp lin,(isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)⟩
  change (ev.toRingHom.mapMatrix P).det ≠ 0
  rw [← RingHom.map_det]; exact hv

omit [Infinite K] in
private theorem extract_mulVec (f : L →ₗ[K] K) (M : Mat m L) (x : Vec m K) :
    (M.map f).mulVec x = f ∘ M.mulVec (algebraMap K L ∘ x) := by
  funext i; simp only [mulVec,dotProduct,Function.comp_apply,map_sum,Matrix.map_apply]
  apply sum_congr rfl; intro j _
  rw [mul_comm (M i j),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

/-- A rational block may use a different K-matrix even when the ambient
matrix is not projectively rational. Only its action on the given rays
is prescribed. -/
theorem descend_rays {I : Type*} (U : Finset I) (x y : I → Vec m K) (yn : ∀ i ∈ U, y i ≠ 0)
    (M : (Mat m L)ˣ) (rel : ∀ i ∈ U, ∃ c : Lˣ,
      (M:Mat m L).mulVec (algebraMap K L ∘ x i) = (c:L) • (algebraMap K L ∘ y i)) :
    ∃ D : (Mat m K)ˣ, ∀ i ∈ U, ∃ a : Kˣ, y i = (a:K) • (D:Mat m K).mulVec (x i) := by
  obtain ⟨f,hf⟩ := linear_extraction (K := K) M
  refine ⟨hf.unit,?_⟩; intro i hi; obtain ⟨c,h⟩ := rel i hi
  have e : (hf.unit:Mat m K).mulVec (x i) = f c • y i := by
    rw [hf.unit_spec,extract_mulVec,h]; funext j
    change f ((c:L)*algebraMap K L (y i j)) = f c * y i j
    rw [mul_comm (c:L),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  have xn : x i ≠ 0 := by
    intro bad; rw [bad,show algebraMap K L ∘ (0 : Vec m K) = 0 by ext; simp,mulVec_zero] at h
    have zero := (smul_eq_zero.mp h.symm).resolve_left c.ne_zero
    exact yn _ hi (funext fun j => (algebraMap K L).injective ((congrFun zero j).trans (map_zero _).symm))
  have fn : f c ≠ 0 := by
    intro bad; rw [bad,zero_smul] at e
    exact xn (mulVec_injective_of_isUnit hf.unit.isUnit (e.trans (mulVec_zero _).symm))
  refine ⟨(Units.mk0 (f c) fn)⁻¹,?_⟩; rw [e,Units.val_inv_eq_inv_val,Units.val_mk0,inv_smul_smul₀ fn]

end
end E101.Bridge.Run
