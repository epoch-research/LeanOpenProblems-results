import Submission.Proof.HamPartitionBisect

/-! # Coordinate polynomial bisectors

The box of monomials with exponents in `Fin k` has exactly `k^d`
independent coefficients and total degree at most `d*(k-1)`. It gives an
explicit degree bound without an asymptotic binomial-coefficient estimate.
-/
namespace HamPartition
noncomputable section
open MvPolynomial
variable {I G : Type*} [Fintype I] [Fintype G] {d k : ℕ}

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℝ

/-- Simultaneous bisection inside *any* sufficiently large finite-dimensional
space of coordinate polynomials. -/
theorem polynomial_bisection (S : Submodule ℝ (Poly d)) [FiniteDimensional ℝ S]
    (x : I → V d) (w : G → I → ℝ) (hw : ∀ j i, 0 ≤ w j i) (h : Fintype.card G < Module.finrank ℝ S) :
    ∃ p ∈ S, p ≠ 0 ∧ ∀ j,
      2 * (∑ i, if 0 < eval (x i) p then w j i else 0) ≤ ∑ i, w j i ∧
      2 * (∑ i, if eval (x i) p < 0 then w j i else 0) ≤ ∑ i, w j i := by
  obtain ⟨p,hp,hb⟩ := vector_bisection (fun i => ((aeval (x i)).toLinearMap).comp S.subtype) w hw h
  exact ⟨p, p.2, fun e => hp (Subtype.ext e), hb⟩

abbrev Box (d k : ℕ) := Fin d → Fin k

def exponent (a : Box d k) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (a j).val)

theorem exponent_injective : Function.Injective (@exponent d k) := by
  intro a b he
  funext i
  apply Fin.ext
  exact DFunLike.congr_fun he i

def boxMap : (Box d k → ℝ) →ₗ[ℝ] Poly d := ∑ a, (monomial (exponent a)).comp (LinearMap.proj a)

theorem boxMap_apply (c : Box d k → ℝ) : boxMap c = ∑ a, monomial (exponent a) (c a) := by
  simp [boxMap, LinearMap.sum_apply]

@[simp] theorem coeff_boxMap (c : Box d k → ℝ) (a : Box d k) : coeff (exponent a) (boxMap c) = c a := by
  classical
  simp [boxMap_apply, coeff_sum, coeff_monomial, exponent_injective.eq_iff]

theorem degree_boxMap (c : Box d k → ℝ) : (boxMap c).totalDegree ≤ d * (k-1) := by
  rw [boxMap_apply]
  apply totalDegree_finsetSum_le
  intro a _
  apply (totalDegree_monomial_le ..).trans
  rw [Finsupp.sum_fintype _ _ (by simp)]
  calc
    _ ≤ ∑ _ : Fin d, (k-1) := Finset.sum_le_sum fun i _ => by
      change (a i).val ≤ k-1; have := (a i).isLt; omega
    _ = _ := by simp

/-- Box-degree polynomial bisection for finite coordinate data (with repetitions). -/
theorem box_bisection (x : I → V d) (w : G → I → ℝ) (hw : ∀ j i, 0 ≤ w j i)
    (hk : Fintype.card G < k ^ d) : ∃ p : Poly d, p ≠ 0 ∧ p.totalDegree ≤ d * (k-1) ∧ ∀ j,
      2 * (∑ i, if 0 < eval (x i) p then w j i else 0) ≤ ∑ i, w j i ∧
      2 * (∑ i, if eval (x i) p < 0 then w j i else 0) ≤ ∑ i, w j i := by
  classical
  have hdim : Fintype.card G < Module.finrank ℝ (Box d k → ℝ) := by simpa [Box, Module.finrank_pi] using hk
  obtain ⟨c,hc,h⟩ := vector_bisection (fun i => (aeval (x i)).toLinearMap.comp boxMap) w hw hdim
  refine ⟨boxMap c, ?_, degree_boxMap c, h⟩
  intro e
  apply hc
  funext a
  simpa using congrArg (coeff (exponent a)) e

end
end HamPartition
