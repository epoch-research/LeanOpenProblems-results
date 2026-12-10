import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# A determinant residue in a monomial box

If `A X = (uᵢ Xᵢ^(mᵢ+1))ᵢ`, the coefficient of `X^m` in `t det A` is
`t(0) ∏ uᵢ(0)`. This is the only socle calculation needed for seed separation.
No regularity assumption on the original equations is involved.
-/

namespace Audit104.SeedSeparator
noncomputable section
open MvPolynomial Matrix
open scoped Classical

abbrev Poly (h : ℕ) (R : Type*) [CommSemiring R] := MvPolynomial (Fin h) R

private def dropZero {R : Type*} [CommRing R] (n : ℕ) : Poly (n+1) R →+* Poly n R :=
  Polynomial.constantCoeff.comp (finSuccEquiv R n).toRingHom

private theorem coeff_dropZero {R : Type*} [CommRing R] {n : ℕ} (m : Fin n →₀ ℕ)
    (p : Poly (n+1) R) : coeff m (dropZero n p) = coeff (m.cons 0) p :=
  finSuccEquiv_coeff_coeff m p 0

private theorem constantCoeff_dropZero {R : Type*} [CommRing R] {n : ℕ} (p : Poly (n+1) R) :
    constantCoeff (dropZero n p) = constantCoeff p := by
  rw [constantCoeff_eq, coeff_dropZero, constantCoeff_eq]
  congr 1
  ext i; cases i using Fin.cases <;> simp

private theorem coeff_mul_pow_eq_zero {σ R : Type*} [CommRing R] (m : σ →₀ ℕ) (i : σ)
    {k : ℕ} (hk : m i < k) (p : MvPolynomial σ R) : coeff m (p * X i ^ k) = 0 := by
  rw [X_pow_eq_monomial, coeff_mul_monomial', if_neg]
  intro hl
  have hh := hl i
  exact hk.not_ge (by simpa using hh)

private theorem adj_coord {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (z : ι → R) (i : ι) :
    A.det * z i = ∑ j, A.adjugate i j * (A *ᵥ z) j := by
  change _ = (A.adjugate *ᵥ (A *ᵥ z)) i
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl

/-- Top coefficient transformation rule; arbitrary coordinate powers and arbitrary
polynomial multipliers. In particular this detects a nonzero determinant *modulo*
the coordinate powers, not necessarily at the reduced point. -/
theorem box_residue {R : Type*} [CommRing R] {h : ℕ} (m : Fin h →₀ ℕ)
    (A : Matrix (Fin h) (Fin h) (Poly h R)) (u : Fin h → Poly h R)
    (H : A *ᵥ X = fun i ↦ u i * X i ^ (m i + 1)) (t : Poly h R) :
    coeff m (t * A.det) = constantCoeff t * ∏ i, constantCoeff (u i) := by
  induction h with
  | zero =>
    have hm : m = 0 := Subsingleton.elim _ _
    simp [hm, constantCoeff_eq]
  | succ n ih =>
    let φ := dropZero (R := R) n
    have hz : φ (X 0) = 0 := by simp [φ, dropZero, finSuccEquiv_X_zero]
    have hs (j : Fin n) : φ (X j.succ) = X j := by simp [φ, dropZero, finSuccEquiv_X_succ]
    let B := A.submatrix Fin.succ Fin.succ
    have HB : (φ.mapMatrix B) *ᵥ X = fun i ↦ φ (u i.succ) * X i ^ (m.tail i + 1) := by
      funext i
      have hi := congrArg φ (congrFun H i.succ)
      simpa only [mulVec, dotProduct, Fin.sum_univ_succ, map_add, map_sum, map_mul, map_pow,
        hz, mul_zero, zero_add, hs, Finsupp.tail_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        B, submatrix_apply] using hi
    have ha : A.adjugate 0 0 = B.det := by
      rw [adjugate_fin_succ_eq_det_submatrix]; simp [B, Fin.succAbove_zero]
    let e := m + Finsupp.single 0 1
    have he : e = m.tail.cons 0 + Finsupp.single 0 (m 0 + 1) := by
      ext i; cases i using Fin.cases <;> simp [e, Finsupp.tail_apply]
    have hadj := adj_coord A X 0
    rw [H] at hadj
    calc
      coeff m (t * A.det) = coeff e (t * (A.det * X 0)) := by
        rw [← mul_assoc, coeff_mul_X]
      _ = ∑ j, coeff e ((t * A.adjugate 0 j * u j) * X j ^ (m j + 1)) := by
        rw [hadj, Finset.mul_sum, coeff_sum]
        simp only [mul_assoc]
      _ = coeff e ((t * A.adjugate 0 0 * u 0) * X 0 ^ (m 0 + 1)) := by
        apply Fintype.sum_eq_single
        intro j hj
        exact coeff_mul_pow_eq_zero e j (by simp [e, Finsupp.single_eq_of_ne hj]) _
      _ = coeff (m.tail.cons 0) ((t * u 0) * B.det) := by
        rw [he, X_pow_eq_monomial, coeff_mul_monomial, mul_one, ha, mul_right_comm t]
      _ = coeff m.tail (φ (t * u 0) * (φ.mapMatrix B).det) := by
        rw [← φ.map_det, ← map_mul]; exact (coeff_dropZero ..).symm
      _ = _ := by
        rw [ih _ _ _ HB, Fin.prod_univ_succ, map_mul, map_mul]
        simp only [φ, constantCoeff_dropZero]; ring

/-- An off-centre kernel vector forces the top residue to vanish. The unit is
`Xⱼ+cⱼ` in the truncated ring, not an entry of the Jacobian. -/
theorem box_residue_off {L : Type*} [Field L] {h : ℕ} (m : Fin h →₀ ℕ)
    (A : Matrix (Fin h) (Fin h) (Poly h L)) (u : Fin h → Poly h L) (c : Fin h → L)
    (H : A *ᵥ (fun i ↦ X i + C (c i)) = fun i ↦ u i * X i ^ (m i + 1))
    {j : Fin h} (hj : c j ≠ 0) : coeff m A.det = 0 := by
  let I := Ideal.span (Set.range (fun i ↦ (X i : Poly h L) ^ (m i + 1)))
  let π := Ideal.Quotient.mk I
  have hpow (i : Fin h) : π (X i ^ (m i + 1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  have hu : IsUnit (π (X j + C (c j))) := by
    rw [map_add]
    exact IsNilpotent.isUnit_add_right_of_commute ⟨m j + 1, (map_pow ..).symm.trans (hpow j)⟩
      (((isUnit_iff_ne_zero.mpr hj).map C).map π) (.all ..)
  have he := adj_coord A (fun i ↦ X i + C (c i)) j
  rw [H] at he
  have hprod := congrArg π he
  simp only [map_mul, map_sum, hpow, mul_zero, Finset.sum_const_zero] at hprod
  obtain ⟨b,hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show A.det ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp (hu.mul_left_eq_zero.mp hprod))
  rw [← hb, coeff_sum]; exact Finset.sum_eq_zero (fun i _ ↦ coeff_mul_pow_eq_zero _ _ (by omega) _)

end
end Audit104.SeedSeparator
