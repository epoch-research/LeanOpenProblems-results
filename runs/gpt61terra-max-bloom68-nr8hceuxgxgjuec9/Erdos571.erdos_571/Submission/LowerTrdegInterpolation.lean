import Submission.LowerTrdegLinear
import Submission.LowerInterpolation

/-!
# Evaluation equations for bounded-degree generic polynomials

This file connects the full-rank interpolation theorem to the finite-family
transcendence-degree obstruction using the actual monomial coefficients.
-/

open Set Cardinal MvPolynomial
open scoped BigOperators Matrix

namespace E571LowerTrdeg

/-- Monomials of total degree at most `d`. -/
abbrev Monomial (σ : Type*) (d : ℕ) := {v : σ →₀ ℕ // v.sum (fun _ e => e) ≤ d}

instance (σ : Type*) [Finite σ] (d : ℕ) : Finite (Monomial σ d) := by
  let b : Module.Basis (Monomial σ d) ℚ (MvPolynomial.restrictTotalDegree σ ℚ d) :=
    MvPolynomial.basisRestrictSupport ℚ _
  exact Module.Finite.finite_basis b

noncomputable instance (σ : Type*) [Finite σ] (d : ℕ) : Fintype (Monomial σ d) :=
  Fintype.ofFinite _

/-- The canonical monomial basis of the bounded-degree polynomial space. -/
noncomputable def monomialBasis (σ K : Type*) [Field K] (d : ℕ) :
    Module.Basis (Monomial σ d) K (MvPolynomial.restrictTotalDegree σ K d) :=
  MvPolynomial.basisRestrictSupport K _

@[simp] theorem monomialBasis_coe (σ K : Type*) [Field K] (d : ℕ) (v : Monomial σ d) :
    ((monomialBasis σ K d v : MvPolynomial.restrictTotalDegree σ K d) : MvPolynomial σ K) =
      MvPolynomial.monomial v.val 1 := by
  classical
  change AddMonoidAlgebra.ofCoeff
      (((Finsupp.supportedEquivFinsupp (R := K) (M := K)
        {v : σ →₀ ℕ | v.sum (fun _ e => e) ≤ d}).symm (Finsupp.single v 1)) :
          (σ →₀ ℕ) →₀ K) = _
  rw [Finsupp.supportedEquivFinsupp_symm_single, AddMonoidAlgebra.ofCoeff_single]
  rfl

/-- The linear evaluation matrix for `J` separate coefficient families.
Its row indices are a polynomial label and a distinct evaluation point. -/
noncomputable def evaluationMatrix {σ J K : Type*} [Field K] [Finite σ] (d : ℕ)
    (P : Finset (σ → K)) : Matrix (J × ↥P) (J × Monomial σ d) K := by
  classical
  exact fun ij km => if ij.1 = km.1 then
    MvPolynomial.eval ij.2.val (MvPolynomial.monomial km.2.val 1) else 0

/-- Surjectivity of the explicit monomial matrix, as a consequence of
multivariate interpolation. This is valid over every field. -/
theorem evaluationMatrix_surjective {σ J K : Type*} [Field K] [Finite σ] [Fintype J]
    (d : ℕ) (P : Finset (σ → K)) (hd : P.card ≤ d + 1) :
    Function.Surjective (evaluationMatrix (J := J) d P).mulVec := by
  classical
  intro target
  obtain ⟨polys, hpolys⟩ := E571LowerInterpolation.evalFamily_surjective J P d hd
    (fun j p => target (j, p))
  let b := monomialBasis σ K d
  let v : (J × Monomial σ d) → K := fun jm => b.repr (polys jm.1) jm.2
  refine ⟨v, ?_⟩
  funext jp
  rcases jp with ⟨j, p⟩
  have hrepr : (∑ m, b.repr (polys j) m *
      MvPolynomial.eval p.val (MvPolynomial.monomial m.val 1)) = target (j, p) := by
    have heval := congrArg (fun q : E571LowerInterpolation.boundedPolynomials
      (σ := σ) (F := K) d => (E571LowerInterpolation.evalLinear P d q) p)
      (b.sum_repr (polys j))
    have htarget := congrFun (congrFun hpolys j) p
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
    change (∑ m, b.repr (polys j) m * MvPolynomial.eval p.val (b m).val) =
      MvPolynomial.eval p.val (polys j).val at heval
    simp only [b, monomialBasis_coe] at heval
    change MvPolynomial.eval p.val (polys j).val = target (j, p) at htarget
    exact heval.trans htarget
  change (∑ jm : J × Monomial σ d, evaluationMatrix d P (j, p) jm * v jm) = _
  simp only [evaluationMatrix, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single j]
  · simpa only [↓reduceIte, v, mul_comm] using hrepr
  · intro j' _ hne
    simp [hne.symm]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- The polynomial with exactly the indicated bounded monomial coefficients. -/
noncomputable def genericPolynomial {σ J L : Type*} [Field L] [Finite σ] (d : ℕ)
    (c : (J × Monomial σ d) → L) (j : J) : MvPolynomial σ L :=
  ∑ m : Monomial σ d, MvPolynomial.monomial m.val (c (j, m))

theorem genericPolynomial_totalDegree {σ J L : Type*} [Field L] [Finite σ] (d : ℕ)
    (c : (J × Monomial σ d) → L) (j : J) :
    (genericPolynomial d c j).totalDegree ≤ d := by
  classical
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  exact (MvPolynomial.totalDegree_monomial_le m.val (c (j, m))).trans m.property

/-- The displayed coefficients really are the standard monomial coefficients,
not coordinates in a basis that depends on the evaluated points. -/
theorem genericPolynomial_coeff {σ J L : Type*} [Field L] [Finite σ] (d : ℕ)
    (c : (J × Monomial σ d) → L) (j : J) (m : Monomial σ d) :
    MvPolynomial.coeff m.val (genericPolynomial d c j) = c (j, m) := by
  classical
  rw [genericPolynomial, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single m]
  · simp [MvPolynomial.coeff_monomial]
  · intro v _ hv
    have hne : v.val ≠ m.val := fun h => hv (Subtype.ext h)
    simp [MvPolynomial.coeff_monomial, hne]
  · intro hm
    exact (hm (Finset.mem_univ m)).elim

/-- Evaluation of the generic polynomial is the monomial matrix product,
including when the point lies in a proper intermediate coordinate field. -/
theorem eval_genericPolynomial {F L σ J : Type*} [Field F] [Field L] [Algebra F L]
    [Finite σ] (K : IntermediateField F L) (d : ℕ)
    (c : (J × Monomial σ d) → L) (j : J) (p : σ → K) :
    MvPolynomial.eval (fun i => (p i : L)) (genericPolynomial d c j) =
      ∑ m : Monomial σ d,
        ((MvPolynomial.eval p (MvPolynomial.monomial m.val 1) : K) : L) * c (j, m) := by
  classical
  simp only [genericPolynomial, MvPolynomial.eval_sum, MvPolynomial.eval_monomial, one_mul]
  apply Finset.sum_congr rfl
  intro m hm
  have hprod : ((m.val.prod (fun i n => p i ^ n) : K) : L) =
      m.val.prod (fun i n => (p i : L) ^ n) := by
    simp [Finsupp.prod]
  rw [hprod, mul_comm]

/-- Each row of the explicit matrix is precisely one generic-polynomial
vanishing equation. -/
theorem evaluationMatrix_dot_coeff {F L σ J : Type*} [Field F] [Field L] [Algebra F L]
    [Finite σ] [Fintype J] (K : IntermediateField F L) (d : ℕ)
    (P : Finset (σ → K)) (c : (J × Monomial σ d) → L) (j : J) (p : ↥P) :
    (∑ jm, ((evaluationMatrix (J := J) d P (j, p) jm : K) : L) * c jm) =
      MvPolynomial.eval (fun i => (p.val i : L)) (genericPolynomial d c j) := by
  classical
  rw [eval_genericPolynomial K d c j p.val]
  simp only [Fintype.sum_prod_type, evaluationMatrix]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
  · intro j' _ hne
    simp [hne.symm]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- The actual relative transcendence-degree bound for the field generated by
coordinates over the independent generic coefficients. It applies before any
test coordinates are chosen. -/
theorem generic_evaluation_relative_trdeg
    {F L σ J Z : Type*} [Field F] [Field L] [Algebra F L]
    [Finite σ] [Fintype J] [Fintype Z]
    (d : ℕ) (z : Z → L) (c : (J × Monomial σ d) → L)
    (P : Finset (σ → IntermediateField.adjoin F (Set.range z)))
    (hd : P.card ≤ d + 1)
    (heval : ∀ (j : J) (p : ↥P),
      MvPolynomial.eval (fun i => (p.val i : L)) (genericPolynomial d c j) = 0)
    (hc : AlgebraicIndependent F c) :
    Algebra.trdeg (IntermediateField.adjoin F (Set.range c))
        (IntermediateField.adjoin (IntermediateField.adjoin F (Set.range c)) (Set.range z)) +
      (Fintype.card J * P.card : ℕ) ≤ Fintype.card Z := by
  let A := evaluationMatrix (J := J) d P
  have honto : Function.Surjective A.mulVec := evaluationMatrix_surjective d P hd
  have heq : ∀ ip, ∑ jm, (A ip jm : L) * c jm = 0 := by
    rintro ⟨j, p⟩
    rw [evaluationMatrix_dot_coeff (IntermediateField.adjoin F (Set.range z)) d P c j p]
    exact heval j p
  have hbudget := trdeg_add_rows_le_of_independent_rows z c A
    (rows_independent_of_mulVec_surjective A honto) heq
  have hrelative := relative_trdeg_of_budget c z (Fintype.card (J × ↥P)) hc hbudget
  simpa only [Fintype.card_prod, Fintype.card_coe] using hrelative

/-- Full evaluation-to-transcendence obstruction, with monomial coefficients.
Distinct evaluation points, joint algebraic independence, and the polynomial
vanishing equations are explicit hypotheses. -/
theorem generic_evaluation_test_count
    {F L σ J Z T : Type*} [Field F] [Field L] [Algebra F L]
    [Finite σ] [Fintype J] [Fintype Z] [Fintype T]
    (d : ℕ) (z : Z → L) (c : (J × Monomial σ d) → L) (t : T → L)
    (P : Finset (σ → IntermediateField.adjoin F (Set.range z)))
    (hd : P.card ≤ d + 1)
    (heval : ∀ (j : J) (p : ↥P),
      MvPolynomial.eval (fun i => (p.val i : L)) (genericPolynomial d c j) = 0)
    (ht : ∀ i, t i ∈ IntermediateField.adjoin F (Set.range z))
    (hind : AlgebraicIndependent F (Sum.elim c t)) :
    Fintype.card J * P.card + Fintype.card T ≤ Fintype.card Z := by
  let A := evaluationMatrix (J := J) d P
  have honto : Function.Surjective A.mulVec := evaluationMatrix_surjective d P hd
  have heq : ∀ ip, ∑ jm, (A ip jm : L) * c jm = 0 := by
    rintro ⟨j, p⟩
    rw [evaluationMatrix_dot_coeff (IntermediateField.adjoin F (Set.range z)) d P c j p]
    exact heval j p
  have hcount := independent_test_count_of_surjective z c t A honto heq ht hind
  simpa only [Fintype.card_prod, Fintype.card_coe] using hcount

#print axioms evaluationMatrix_surjective
#print axioms genericPolynomial_coeff
#print axioms generic_evaluation_relative_trdeg
#print axioms generic_evaluation_test_count

end E571LowerTrdeg
