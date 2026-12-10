import Submission.E101.Field.CriticalBase
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Critical values on a polynomial incidence table

Use `k := ℚ`, `K := ℝ` for a real board. Both the column type `ι` and the row
index type `ρ` are arbitrary. A motion assigns a scalar to **every** column;
only each individual row has finite support. No assertion that a motion is
tangent to a curve of solutions is needed. A rational reading on a regular
chart is presented as `p/q` with `aeval x q ≠ 0`. The same result over a larger
base field holds its coefficients (for example pin values) fixed.
-/

namespace E101.Critical

open MvPolynomial

noncomputable section

variable {k K ι ρ : Type*} [Field k] [Field K] [Algebra k K]

/-- One evaluated Jacobian row applied to a full column motion. -/
def jacobianRow (x w : ι → K) (p : MvPolynomial ι k) : K :=
  ∑ i ∈ p.vars, aeval x (pderiv i p) * w i

/-- Compatibility is tested against every row of the given parent, not just
against those mentioning a variable of the reading. -/
def Compatible (F : ρ → MvPolynomial ι k) (x w : ι → K) : Prop :=
  ∀ r, jacobianRow x w (F r) = 0

/-- In the polynomial differential module only variables of `p` contribute. -/
private theorem polynomial_D_eq_sum (p : MvPolynomial ι k) :
    KaehlerDifferential.D k _ p = ∑ i ∈ p.vars,
      pderiv i p • KaehlerDifferential.D k _ (X i : MvPolynomial ι k) := by
  classical
  let b := KaehlerDifferential.mvPolynomialBasis k ι
  let u := KaehlerDifferential.D k _ p
  have hs : (b.repr u).support ⊆ p.vars := by
    intro i hi
    contrapose! hi
    simpa [b, u] using pderiv_eq_zero_of_notMem_vars hi
  have h := b.linearCombination_repr u
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by simp)] at h
  simpa [b, u] using h.symm

/-- Apply any polynomial derivation to the finite expansion of `dp`. Its
codomain module determines where the partial derivatives act as scalars. -/
theorem polynomial_derivation_eq_sum {M : Type*} [AddCommGroup M] [Module k M]
    [Module (MvPolynomial ι k) M] [IsScalarTower k (MvPolynomial ι k) M]
    (d : Derivation k (MvPolynomial ι k) M) (p : MvPolynomial ι k) :
    d p = ∑ i ∈ p.vars, pderiv i p • d (X i) := by
  simpa only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D] using
    congrArg d.liftKaehlerDifferential (polynomial_D_eq_sum p)

/-- Algebraic chain rule, including for an infinite tuple: evaluating a
polynomial and applying `D` is its Jacobian row on `i ↦ D (x i)`. -/
theorem derivation_aeval (D : Derivation k K K) (x : ι → K) (p : MvPolynomial ι k) :
    D (aeval x p) = jacobianRow x (D ∘ x) p := by
  let : Algebra (MvPolynomial ι k) K := (aeval x).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) K :=
    .of_algebraMap_eq fun r => (aeval_C x r).symm
  let d := D.compAlgebraMap (MvPolynomial ι k)
  exact (polynomial_derivation_eq_sum d p).trans (Finset.sum_congr rfl fun i _ =>
    congrArg (aeval x (pderiv i p) * ·) (congrArg D (aeval_X x i)))

/-- Differentiating the actual incidence identities supplies a compatible
motion, simultaneously on all columns. -/
theorem derivation_compatible (D : Derivation k K K) (F : ρ → MvPolynomial ι k)
    (x : ι → K) (hF : ∀ r, aeval x (F r) = 0) : Compatible F x (D ∘ x) := by
  intro r
  rw [← derivation_aeval, hF r, map_zero]

/-- Quotient rule on a chart. The numerator and denominator can involve
different finite sets of variables. -/
def quotientRow (x w : ι → K) (p q : MvPolynomial ι k) : K :=
  (jacobianRow x w p * aeval x q - aeval x p * jacobianRow x w q) / (aeval x q) ^ 2

theorem derivation_quotient (D : Derivation k K K) (x : ι → K) (p q : MvPolynomial ι k)
    (hq : aeval x q ≠ 0) :
    D (aeval x p / aeval x q) = quotientRow x (D ∘ x) p q := by
  rw [quotientRow, ← derivation_aeval, ← derivation_aeval, D.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

/-- **Differential-to-algebraic critical values.** If the quotient differential
vanishes on every compatible motion of a solution, its value is algebraic over
the coefficient field. In particular `ι` and/or `ρ` can be `ℕ`. -/
theorem isAlgebraic_of_quotient_critical [CharZero k] (F : ρ → MvPolynomial ι k)
    (x : ι → K) (hF : ∀ r, aeval x (F r) = 0) (p q : MvPolynomial ι k)
    (hq : aeval x q ≠ 0) (hcrit : ∀ w, Compatible F x w → quotientRow x w p q = 0) :
    IsAlgebraic k (aeval x p / aeval x q) := by
  apply (isAlgebraic_iff_forall_derivation_eq_zero _).mpr
  intro D
  rw [derivation_quotient D x p q hq]
  exact hcrit _ (derivation_compatible D F x hF)

/-- Polynomial reading, without wrapping it in a quotient by `1`. -/
theorem isAlgebraic_of_polynomial_critical [CharZero k] (F : ρ → MvPolynomial ι k)
    (x : ι → K) (hF : ∀ r, aeval x (F r) = 0) (p : MvPolynomial ι k)
    (hcrit : ∀ w, Compatible F x w → jacobianRow x w p = 0) : IsAlgebraic k (aeval x p) := by
  apply (isAlgebraic_iff_forall_derivation_eq_zero _).mpr
  intro D
  rw [derivation_aeval]
  exact hcrit _ (derivation_compatible D F x hF)

end

end E101.Critical
