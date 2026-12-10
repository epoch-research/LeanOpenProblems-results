import Submission.Proof.SpanWallInterpolation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Derivation.Basic

/-! # Clearing the constant scalar chart on the first-jet plane -/

namespace Audit104.LayerWall
noncomputable section
open Audit104.SpanWall Finset
open scoped Classical
variable {F : Type*} [Field F]

/-- Clear `(U-c)^(2D)` after substituting `((U-c)⁻¹, -V/(U-c)^2)`.
The velocity variable is slot 1, not the outer position. -/
def raw (D : ℕ) (c : F) (p : PlanePoly F) : PlanePoly F :=
  ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) *
    (MvPolynomial.X 0 - MvPolynomial.C c) ^ (2*D - (m 0 + 2*m 1)) * (-MvPolynomial.X 1) ^ m 1

private theorem monomial_bound {D : ℕ} {p : PlanePoly F} (hd : p.totalDegree ≤ D) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ p.support) : m 0 + m 1 ≤ D := by
  have h : m.degree ≤ D := (MvPolynomial.le_totalDegree hm).trans hd
  simpa only [Finsupp.degree_eq_sum, Fin.sum_univ_two] using h

theorem raw_degree {D : ℕ} (c : F) {p : PlanePoly F} (hd : p.totalDegree ≤ D) : (raw D c p).totalDegree ≤ 2*D := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  have h := monomial_bound hd hm
  have h₁ : ((MvPolynomial.X 0 - MvPolynomial.C c : PlanePoly F)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub ..).trans (by simp)
  apply (MvPolynomial.totalDegree_mul ..).trans
  apply (Nat.add_le_add (MvPolynomial.totalDegree_mul ..) (MvPolynomial.totalDegree_pow ..)).trans
  simp only [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X, mul_one]
  have hb := (MvPolynomial.totalDegree_pow (MvPolynomial.X 0 - MvPolynomial.C c : PlanePoly F)
    (2*D-(m 0+2*m 1))).trans (Nat.mul_le_mul_left _ h₁)
  rw [mul_one] at hb; omega

theorem eval_raw {D : ℕ} (c : F) {p : PlanePoly F} (hd : p.totalDegree ≤ D) (x v : F) (hx : x ≠ c) :
    atPoint (raw D c p) x v = (x-c)^(2*D) * atPoint p (x-c)⁻¹ ((x-c)⁻¹^2 * (-v)) := by
  rw [atPoint_sum p, Finset.mul_sum]
  simp only [atPoint, raw, map_sum, map_mul, map_pow, map_sub, map_neg, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  apply sum_congr rfl
  intro m hm
  have h := monomial_bound hd hm
  have hexp : (x-c)^(2*D-(m 0+2*m 1)) = (x-c)^(2*D) * ((x-c)⁻¹)^(m 0+2*m 1) := by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hx)), ← pow_add,
      Nat.sub_add_cancel (show m 0+2*m 1 ≤ 2*D by omega)]
  rw [hexp, pow_add, pow_mul, mul_pow]; ring

/-- Birational nonvanishing. Testing the pullback away from its exceptional
line suffices; no genericity of the finite sample or the chosen reading. -/
theorem raw_ne [Infinite F] {D : ℕ} (c : F) {p : PlanePoly F} (hp : p ≠ 0) (hd : p.totalDegree ≤ D) :
    raw D c p ≠ 0 := by
  intro hz
  apply hp
  apply (mul_eq_zero.mp (show MvPolynomial.X 0 * p = 0 from ?_)).resolve_left (MvPolynomial.X_ne_zero _)
  apply MvPolynomial.funext
  intro w
  simp only [map_zero, map_mul, MvPolynomial.eval_X]
  rcases eq_or_ne (w 0) 0 with he | he
  · simp [he]
  have hn : (w 0)⁻¹+c ≠ c := by simpa using inv_ne_zero he
  have h := eval_raw c hd ((w 0)⁻¹+c) (-((w 0)⁻¹^2 * w 1)) hn
  rw [hz, show atPoint (0 : PlanePoly F) _ _ = 0 from map_zero _] at h
  simp only [add_sub_cancel_right, inv_inv, neg_neg] at h
  have hs : w 0 ^ 2 * ((w 0)⁻¹ ^ 2 * w 1) = w 1 := by field_simp
  rw [hs] at h
  have hw : ![w 0, w 1] = w := by funext i; fin_cases i <;> rfl
  have hzero := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (inv_ne_zero he))
  simpa only [atPoint, hw, hzero, mul_zero] using congrArg (w 0 * ·) hzero

/-- Vanishing transfers to the actual jet of the original coordinate, not the
jet of a polynomial at the reading. Only the chart center must be avoided. -/
theorem raw_jet_zero {k : Type*} [Field k] [Algebra k F] (δ : Derivation k F F) {D : ℕ} {p : PlanePoly F}
    (hd : p.totalDegree ≤ D) (c : k) (y : F) (hy : y ≠ algebraMap k F c)
    (h : atPoint p (y-algebraMap k F c)⁻¹ (δ (y-algebraMap k F c)⁻¹) = 0) :
    atPoint (raw D (algebraMap k F c) p) y (δ y) = 0 := by
  rw [eval_raw _ hd _ _ hy]
  rw [δ.leibniz_inv, map_sub, Derivation.map_algebraMap, sub_zero, smul_eq_mul, neg_mul, ← mul_neg] at h
  rw [h, mul_zero]

end
end Audit104.LayerWall
