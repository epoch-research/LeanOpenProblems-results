import Submission.LowerDensityMoment
import Submission.LowerTrdegHost

/-!
# Counting polynomial coefficient assignments

The monomial coordinates used by `genericHost` are equivalent to independent
bounded-degree polynomial families.  Consequently the interpolation theorem
counts coefficient assignments vanishing on any set of at most `d+1` points.
In particular distinct potential edges have pairwise independent indicators.
-/

open Finset MvPolynomial
open scoped BigOperators Classical
open E571LowerTrdeg E571LowerInterpolation

namespace E571LowerDensity

variable {σ J K : Type*} [Field K] [Finite σ] [Fintype J]

/-- Monomial coefficient tuples are precisely families of polynomials of
bounded total degree. -/
noncomputable def coefficientEquiv (d : ℕ) :
    ((J × Monomial σ d) → K) ≃ (J → boundedPolynomials (σ := σ) (F := K) d) :=
  (Equiv.curry J (Monomial σ d) K).trans
    (Equiv.piCongrRight fun _ => (monomialBasis σ K d).equivFun.symm.toEquiv)

/-- The abstract basis equivalence really constructs the polynomial used in
`genericHost`, with the given monomial coefficients. -/
theorem coefficientEquiv_polynomial (d : ℕ) (c : (J × Monomial σ d) → K) (j : J) :
    ((coefficientEquiv d c j : boundedPolynomials (σ := σ) (F := K) d) : MvPolynomial σ K) =
      genericPolynomial d c j := by
  classical
  change (((monomialBasis σ K d).equivFun.symm (fun m => c (j, m)) :
    boundedPolynomials (σ := σ) (F := K) d) : MvPolynomial σ K) = _
  rw [Module.Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul, monomialBasis_coe,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one, genericPolynomial]

/-- The edge event for a point of the combined left/right coordinate space. -/
noncomputable def vanishesAt (d : ℕ) (c : (J × Monomial σ d) → K) (x : σ → K) : Prop :=
  ∀ j, MvPolynomial.eval x (genericPolynomial d c j) = 0

/-- Exact simultaneous vanishing count in the actual monomial coefficient
coordinates; this includes arbitrary sets of one and two distinct edges. -/
theorem coefficient_vanishing_card [Fintype K] (d : ℕ) (s : Finset (σ → K))
    (hd : s.card ≤ d + 1) :
    Nat.card {c : (J × Monomial σ d) → K // ∀ x ∈ s, vanishesAt d c x} *
        (Fintype.card K) ^ (Fintype.card J * s.card) =
      Nat.card ((J × Monomial σ d) → K) := by
  classical
  let e := coefficientEquiv (σ := σ) (J := J) (K := K) d
  have he (c : (J × Monomial σ d) → K) :
      (∀ x ∈ s, vanishesAt d c x) ↔ e c ∈ (evalFamily J s d).ker := by
    rw [LinearMap.mem_ker]
    simp only [funext_iff, Pi.zero_apply]
    change (∀ x ∈ s, ∀ j, MvPolynomial.eval x (genericPolynomial d c j) = 0) ↔
      ∀ j (x : ↥s), MvPolynomial.eval x.val (e c j).val = 0
    simp only [e, coefficientEquiv_polynomial]
    constructor
    · intro h j x
      exact h x.val x.property j
    · intro h x hx j
      exact h j ⟨x, hx⟩
  let eker : {c : (J × Monomial σ d) → K // ∀ x ∈ s, vanishesAt d c x} ≃
      (evalFamily J s d).ker := e.subtypeEquiv he
  have h := evalFamily_zero_card J s d hd
  rw [← Nat.card_congr eker, ← Nat.card_congr e] at h
  simpa only [Nat.card_eq_fintype_card] using h

/-- Exact count for any single potential edge. -/
theorem single_vanishing_card [Fintype K] (d : ℕ) (x : σ → K) :
    (Finset.univ.filter (fun c : (J × Monomial σ d) → K => vanishesAt d c x)).card *
      (Fintype.card K) ^ Fintype.card J = Fintype.card ((J × Monomial σ d) → K) := by
  classical
  have h := coefficient_vanishing_card (J := J) d ({x} : Finset (σ → K)) (by simp)
  simpa only [Finset.card_singleton, mul_one, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.mem_singleton, forall_eq] using h

/-- Exact joint count for two distinct potential edges. -/
theorem pair_vanishing_card [Fintype K] (d : ℕ) (hd : 1 ≤ d)
    (x y : σ → K) (hxy : x ≠ y) :
    (Finset.univ.filter (fun c : (J × Monomial σ d) → K =>
      vanishesAt d c x ∧ vanishesAt d c y)).card *
      ((Fintype.card K) ^ Fintype.card J) ^ 2 =
        Fintype.card ((J × Monomial σ d) → K) := by
  classical
  have h := coefficient_vanishing_card (J := J) d ({x, y} : Finset (σ → K)) (by
    rw [Finset.card_pair hxy]; omega)
  simpa only [Finset.card_pair hxy, pow_mul, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq] using h

/-- Single-edge indicator mean in rational finite-sum form. -/
theorem single_indicator_sum [Fintype K] (d : ℕ) (x : σ → K) :
    ∑ c : (J × Monomial σ d) → K, edgeIndicator (vanishesAt d) c x =
      (Fintype.card ((J × Monomial σ d) → K) : ℚ) *
        (1 / (Fintype.card K : ℚ)^Fintype.card J) := by
  classical
  have hc := single_vanishing_card (J := J) d x
  have hc' : ((Finset.univ.filter (fun c : (J × Monomial σ d) → K =>
      vanishesAt d c x)).card : ℚ) * (Fintype.card K : ℚ)^Fintype.card J =
      (Fintype.card ((J × Monomial σ d) → K) : ℚ) := by exact_mod_cast hc
  have hq : (Fintype.card K : ℚ)^Fintype.card J ≠ 0 := by positivity
  rw [show (∑ c : (J × Monomial σ d) → K, edgeIndicator (vanishesAt d) c x) =
      ((Finset.univ.filter (fun c : (J × Monomial σ d) → K => vanishesAt d c x)).card : ℚ) by
        exact Finset.sum_boole _ _]
  field_simp
  exact hc'

/-- The two distinct indicators have joint mean `q^(-2|J|)`, hence are
pairwise independent. -/
theorem pair_indicator_sum [Fintype K] (d : ℕ) (hd : 1 ≤ d)
    (x y : σ → K) (hxy : x ≠ y) :
    ∑ c : (J × Monomial σ d) → K,
      edgeIndicator (vanishesAt d) c x * edgeIndicator (vanishesAt d) c y =
        (Fintype.card ((J × Monomial σ d) → K) : ℚ) *
          (1 / (Fintype.card K : ℚ)^Fintype.card J)^2 := by
  classical
  have hc := pair_vanishing_card (J := J) d hd x y hxy
  have hc' : ((Finset.univ.filter (fun c : (J × Monomial σ d) → K =>
      vanishesAt d c x ∧ vanishesAt d c y)).card : ℚ) *
        ((Fintype.card K : ℚ)^Fintype.card J)^2 =
      (Fintype.card ((J × Monomial σ d) → K) : ℚ) := by exact_mod_cast hc
  have hq : (Fintype.card K : ℚ)^Fintype.card J ≠ 0 := by positivity
  have hsum : (∑ c : (J × Monomial σ d) → K,
      edgeIndicator (vanishesAt d) c x * edgeIndicator (vanishesAt d) c y) =
      ((Finset.univ.filter (fun c : (J × Monomial σ d) → K =>
        vanishesAt d c x ∧ vanishesAt d c y)).card : ℚ) := by
    calc
      _ = ∑ c : (J × Monomial σ d) → K,
          if vanishesAt d c x ∧ vanishesAt d c y then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hx : vanishesAt d c x <;> by_cases hy : vanishesAt d c y <;>
          simp [edgeIndicator, hx, hy]
      _ = _ := Finset.sum_boole _ _
  rw [hsum]
  field_simp
  exact hc'

#print axioms coefficientEquiv_polynomial
#print axioms coefficient_vanishing_card
#print axioms single_vanishing_card
#print axioms pair_vanishing_card
#print axioms single_indicator_sum
#print axioms pair_indicator_sum

end E571LowerDensity
