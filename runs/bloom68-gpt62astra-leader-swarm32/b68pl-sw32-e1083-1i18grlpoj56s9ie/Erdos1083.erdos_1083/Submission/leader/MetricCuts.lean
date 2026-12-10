import Submission.CurvePalette
import Submission.CurveZeros

/-! # Linear physical tests on curve arcs -/

open Finset MvPolynomial Module
open scoped BigOperators

namespace Erdos1083.CurvePalette

variable {ι X A R : Type*} [Fintype ι] [CommRing R] [Algebra ℝ R] [IsDomain R]

/-- Affine real linear forms on a curve with Hilbert bound `H(n) ≤ e*(n+1)` are either
identically zero or have at most `e` distinct zeros on any union of real arcs. -/
theorem linear_cut_alternative (D : Arcs A X) (coord : X → ι → ℝ) (hinj : Set.InjOn coord D.carrier)
    (φ : MvPolynomial ι ℝ →ₐ[ℝ] R) (hon : ∀ x∈D.carrier, RingHom.ker φ ≤ RingHom.ker (aeval (coord x)))
    {e : ℕ} (hH : ∀ n, finrank ℝ ((restrictTotalDegree ι ℝ n).map φ.toLinearMap) ≤ e*(n+1))
    (f : MvPolynomial ι ℝ) (hf : f.totalDegree ≤ 1) (Q : X→Prop) (hq : ∀ x∈D.carrier, aeval (coord x) f = 0 ↔ Q x) :
    (∀ x ∈ D.carrier, Q x) ∨ (∀ W : Finset X, (∀ x∈W, x∈D.carrier ∧ Q x) → W.card ≤ e) := by
  classical
  by_cases hφ : φ f = 0
  · exact Or.inl (fun x hx => (hq x hx).mp (hon x hx (show f∈RingHom.ker φ from hφ)))
  · right; intro W hW
    let V := W.image coord
    have H (v) (hv:v∈V) : RingHom.ker φ ≤ RingHom.ker (aeval v) ∧ aeval v f = 0 := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨hc,hq'⟩ := hW _ hx
      exact ⟨hon x hc,(hq x hc).mpr hq'⟩
    have ht := BezoutCut.card_curve_zeros φ V (fun v hv => (H v hv).1) hH f hφ (fun v hv => (H v hv).2)
    rw [card_image_of_injOn (hinj.mono (fun x hx => (hW x hx).1))] at ht
    calc _ ≤ f.totalDegree*e := ht
         _ ≤ _ := (Nat.mul_le_mul_right _ hf).trans_eq (one_mul _)

abbrev Euc (n:ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def bisector {n:ℕ} (p q:Euc n) : MvPolynomial (Fin n) ℝ :=
  ∑ i, (C (p i ^ 2 - q i ^ 2) + C (2*(q i - p i)) * MvPolynomial.X i)

lemma degree_bisector {n:ℕ} (p q:Euc n) : (bisector p q).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le; intro i hi
  apply (totalDegree_add _ _).trans; rw [max_le_iff]; constructor
  · rw [totalDegree_C]; omega
  · apply (totalDegree_mul _ _).trans; rw [totalDegree_C,totalDegree_X]

lemma eval_bisector {n:ℕ} (p q x:Euc n) : aeval x.ofLp (bisector p q) = dist p x^2 - dist q x^2 := by
  simp only [bisector, map_sum, map_add,map_mul,aeval_C,aeval_X,EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs]
  rw [← sum_sub_distrib]
  apply sum_congr rfl; intro i hi; change (p i^2-q i^2) + (2*(q i-p i))*x i = (p i-x i)^2-(q i-x i)^2; ring

/-- The metric dichotomy on Euclidean arcs, requiring only specialization of the physical
points to the given generic coordinate tuple. -/
theorem euclidean_bisectors {n:ℕ} (D : Arcs A (Euc n))
    (φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] R) (hon : ∀ x∈D.carrier, RingHom.ker φ ≤ RingHom.ker (aeval x.ofLp))
    {e : ℕ} (hH : ∀ k, finrank ℝ ((restrictTotalDegree (Fin n) ℝ k).map φ.toLinearMap) ≤ e*(k+1))
    (p q:Euc n) : (∀ x ∈ D.carrier, dist p x = dist q x) ∨
      (∀ W : Finset (Euc n), (∀ x∈W, x∈D.carrier ∧ dist p x = dist q x) → W.card ≤ e) := by
  apply linear_cut_alternative D (fun x => x.ofLp) (WithLp.ofLp_injective _).injOn φ hon hH (bisector p q) (degree_bisector _ _)
  intro x _; rw [eval_bisector,sub_eq_zero,sq_eq_sq₀ dist_nonneg dist_nonneg]

end Erdos1083.CurvePalette
