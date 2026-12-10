import FormalConjecturesUtil
import Submission.PolynomialInterpolation

/-! Independent coefficient rows obtained from a surjective evaluation map. -/

namespace Erdos571.CoefficientRows

open Module

variable {I J K V : Type*} [Field K] [AddCommGroup V] [Module K V]

open scoped Classical in
/-- Rows of a linear evaluation map, in the coordinates of a chosen basis. -/
noncomputable def rows [Finite I] (b : Basis I K V) (f : V →ₗ[K] (J → K)) :
    J → (I →₀ K) :=
  fun j => b.dualBasis.repr ((LinearMap.proj j).comp f)

@[simp]
theorem rows_apply [Finite I] (b : Basis I K V) (f : V →ₗ[K] (J → K))
    (j : J) (i : I) : rows b f j i = f (b i) j := by
  classical
  simp [rows]

/-- Independent evaluation constraints give independent coefficient rows. -/
theorem linearIndependent_rows [Finite I] [Finite J] (b : Basis I K V)
    (f : V →ₗ[K] (J → K)) (hf : Function.Surjective f) :
    LinearIndependent K (rows b f) := by
  classical
  have hproj (j : J) : (Pi.basisFun K J).dualBasis j = LinearMap.proj j := by
    ext x
    simp [Pi.basisFun_repr]
  have h := (Pi.basisFun K J).dualBasis.linearIndependent.map' f.dualMap
    (LinearMap.ker_eq_bot.mpr (LinearMap.dualMap_injective_of_surjective hf))
  have h' := h.map' b.dualBasis.repr.toLinearMap
    (LinearMap.ker_eq_bot.mpr b.dualBasis.repr.injective)
  change LinearIndependent K (fun j =>
    b.dualBasis.repr (f.dualMap ((Pi.basisFun K J).dualBasis j))) at h'
  simp only [hproj] at h'
  exact h'

/-- The coefficient-row pairing recovers the evaluation of the vector. -/
theorem row_pairing [Finite I] (b : Basis I K V) (f : V →ₗ[K] (J → K))
    (v : V) (j : J) :
    Finsupp.linearCombination K (fun i => b.repr v i) (rows b f j) = f v j := by
  classical
  let := Fintype.ofFinite I
  calc
    _ = ∑ i, rows b f j i * b.repr v i := by
      simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    _ = ∑ i, b.repr v i * f (b i) j := by simp only [rows_apply, mul_comm]
    _ = f (∑ i, b.repr v i • b i) j := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = f v j := by rw [b.sum_repr]

/-- The canonical finite index set for coefficients of total degree at most `d`. -/
abbrev MonomialIndex (σ : Type*) (d : ℕ) :=
  {m : σ →₀ ℕ // m.sum (fun _ e => e) ≤ d}

instance monomialIndexFinite (σ : Type*) [Finite σ] (d : ℕ) :
    Finite (MonomialIndex σ d) := by
  have : Module.Finite ℚ (MvPolynomial.restrictSupport ℚ
      {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d}) := by
    change Module.Finite ℚ (MvPolynomial.restrictTotalDegree σ ℚ d)
    infer_instance
  exact (MvPolynomial.basisRestrictSupport ℚ
    {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d}).linearIndependent.finite

/-- Monomial basis on the bounded-degree polynomial space. -/
noncomputable def monomialBasis (σ K : Type*) [Field K] (d : ℕ) :
    Basis (MonomialIndex σ d) K (MvPolynomial.restrictTotalDegree σ K d) :=
  MvPolynomial.basisRestrictSupport K _

@[simp]
theorem monomialBasis_apply (σ K : Type*) [Field K] (d : ℕ) (i : MonomialIndex σ d) :
    ((monomialBasis σ K d i : MvPolynomial.restrictTotalDegree σ K d) :
        MvPolynomial σ K) = MvPolynomial.monomial i.1 1 := by
  classical
  change ((AddMonoidAlgebra.supportedEquivFinsupp
    {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d}).symm (Finsupp.single i 1)).val = _
  simp [AddMonoidAlgebra.supportedEquivFinsupp, MvPolynomial.monomial]

@[simp]
theorem monomialBasis_repr_apply (σ K : Type*) [Field K] (d : ℕ)
    (p : MvPolynomial.restrictTotalDegree σ K d) (i : MonomialIndex σ d) :
    (monomialBasis σ K d).repr p i = MvPolynomial.coeff i.1 p := rfl

/-- Evaluation rows with coefficients indexed by bounded-degree monomials. -/
noncomputable def polynomialRows {σ K J : Type*} [Finite σ] [Field K]
    (x : J → σ → K) (d : ℕ) : J → (MonomialIndex σ d →₀ K) :=
  rows (monomialBasis σ K d) (Erdos571.Interpolation12.polynomialEvaluation x d)

@[simp]
theorem polynomialRows_apply {σ K J : Type*} [Finite σ] [Field K]
    (x : J → σ → K) (d : ℕ) (j : J) (i : MonomialIndex σ d) :
    polynomialRows x d j i = i.1.prod (fun v n => x j v ^ n) := by
  simp [polynomialRows, MvPolynomial.eval_monomial]

/-- Distinct affine points give independent coefficient equations whenever the
polynomial degree is at least one less than the number of points. -/
theorem polynomialRows_linearIndependent {σ K J : Type*}
    [Finite σ] [Field K] [Fintype J] (x : J → σ → K)
    (hx : Function.Injective x) (d : ℕ) (hd : Fintype.card J - 1 ≤ d) :
    LinearIndependent K (polynomialRows x d) :=
  linearIndependent_rows _ _
    (Erdos571.Interpolation12.polynomialEvaluation_surjective x hx d hd)

/-- Pairing a row with the coefficient vector equals evaluation of the polynomial. -/
theorem polynomialRows_pairing {σ K J : Type*} [Finite σ] [Field K]
    (x : J → σ → K) (d : ℕ) (p : MvPolynomial.restrictTotalDegree σ K d) (j : J) :
    Finsupp.linearCombination K (fun i => (monomialBasis σ K d).repr p i)
      (polynomialRows x d j) = MvPolynomial.eval (x j) p :=
  row_pairing _ _ _ _

/-- Evaluation-row entries commute with embedding the coordinate field. -/
theorem polynomialRows_map {σ K L J : Type*} [Finite σ] [Field K] [Field L]
    (f : K →+* L) (x : J → σ → K) (d : ℕ) (j : J) (i : MonomialIndex σ d) :
    f (polynomialRows x d j i) = polynomialRows (fun j v => f (x j v)) d j i := by
  simp only [polynomialRows_apply, map_finsuppProd, map_pow]

/-- Rows over a coordinate field act on polynomial coefficients in any field extension. -/
theorem polynomialRows_pairing_extension {σ K L J : Type*}
    [Finite σ] [Field K] [Field L] [Algebra K L]
    (x : J → σ → K) (d : ℕ) (p : MvPolynomial.restrictTotalDegree σ L d) (j : J) :
    Finsupp.linearCombination K (fun i : MonomialIndex σ d => MvPolynomial.coeff i.1 p)
      (polynomialRows x d j) =
      MvPolynomial.eval (fun v => algebraMap K L (x j v)) p := by
  classical
  let := Fintype.ofFinite (MonomialIndex σ d)
  rw [← polynomialRows_pairing (fun j v => algebraMap K L (x j v)) d p j]
  simp only [Finsupp.linearCombination_apply]
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
  simp [Algebra.smul_def, map_finsuppProd, map_pow]

/-- Put independent equation rows into separate blocks of coefficient variables. -/
noncomputable def blockRows {I J K : Type*} [Field K] (κ : Type*)
    (r : J → (I →₀ K)) : κ × J → (κ × I →₀ K) :=
  fun e => (Finsupp.curryLinearEquiv (α := κ) (β := I) (M := K) K).symm (Finsupp.single e.1 (r e.2))

open scoped Classical in
@[simp]
theorem blockRows_apply {I J K : Type*} [Field K] (κ : Type*)
    (r : J → (I →₀ K)) (a : κ) (j : J) (b : κ) (i : I) :
    blockRows κ r (a, j) (b, i) = if a = b then r j i else 0 := by
  by_cases h : a = b <;> simp [blockRows, h]

theorem blockRows_linearIndependent {I J K : Type*} [Field K] (κ : Type*)
    (r : J → (I →₀ K)) (hr : LinearIndependent K r) :
    LinearIndependent K (blockRows κ r) := by
  classical
  have h0 : LinearIndependent K
      (fun e : Sigma (fun _ : κ => J) => (Finsupp.single e.1 (r e.2) : κ →₀ I →₀ K)) :=
    Finsupp.linearIndependent_single (R := K) (fun _ : κ => r) (fun _ => hr)
  have h1 : LinearIndependent K
      (fun e : κ × J => (Finsupp.single e.1 (r e.2) : κ →₀ I →₀ K)) :=
    h0.comp (Equiv.sigmaEquivProd κ J).symm (Equiv.sigmaEquivProd κ J).symm.injective
  apply LinearIndependent.of_comp
    (Finsupp.curryLinearEquiv (α := κ) (β := I) (M := K) K).toLinearMap
  simpa only [Function.comp_def, LinearEquiv.coe_coe, blockRows,
    LinearEquiv.apply_symm_apply] using h1

theorem blockRows_pairing {I J K M : Type*} [Field K]
    [AddCommMonoid M] [Module K M] (κ : Type*)
    (r : J → (I →₀ K)) (c : κ × I → M) (a : κ) (j : J) :
    Finsupp.linearCombination K c (blockRows κ r (a, j)) =
      Finsupp.linearCombination K (fun i => c (a, i)) (r j) := by
  classical
  simp only [blockRows, Finsupp.linearCombination_apply]
  change (Finsupp.uncurry (Finsupp.single a (r j))).sum (fun i v => v • c i) = _
  rw [Finsupp.sum_uncurry_index, Finsupp.sum_single_index]
  simp

/-- All equations for several polynomials at the same distinct affine points
are jointly independent as linear equations in their separate coefficient blocks. -/
theorem systemRows_linearIndependent {σ K J κ : Type*}
    [Finite σ] [Field K] [Fintype J] (x : J → σ → K)
    (hx : Function.Injective x) (d : ℕ) (hd : Fintype.card J - 1 ≤ d) :
    LinearIndependent K (blockRows κ (polynomialRows x d)) :=
  blockRows_linearIndependent κ _ (polynomialRows_linearIndependent x hx d hd)

/-- The block-row linear relation is exactly the evaluation equation of one polynomial. -/
theorem systemRows_pairing {σ K J κ : Type*} [Finite σ] [Field K]
    (x : J → σ → K) (d : ℕ)
    (p : κ → MvPolynomial.restrictTotalDegree σ K d) (a : κ) (j : J) :
    Finsupp.linearCombination K
        (fun e : κ × MonomialIndex σ d => MvPolynomial.coeff e.2.1 (p e.1))
        (blockRows κ (polynomialRows x d) (a, j)) =
      MvPolynomial.eval (x j) (p a) := by
  rw [blockRows_pairing]
  simpa only [monomialBasis_repr_apply] using polynomialRows_pairing x d (p a) j

/-- Scalar-extension block pairing, in the form needed for transcendence-degree
bounds on generic polynomial coefficients. -/
theorem systemRows_pairing_extension {σ K L J κ : Type*}
    [Finite σ] [Field K] [Field L] [Algebra K L]
    (x : J → σ → K) (d : ℕ)
    (p : κ → MvPolynomial.restrictTotalDegree σ L d) (a : κ) (j : J) :
    Finsupp.linearCombination K
        (fun e : κ × MonomialIndex σ d => MvPolynomial.coeff e.2.1 (p e.1))
        (blockRows κ (polynomialRows x d) (a, j)) =
      MvPolynomial.eval (fun v => algebraMap K L (x j v)) (p a) := by
  rw [blockRows_pairing]
  exact polynomialRows_pairing_extension x d (p a) j

end Erdos571.CoefficientRows
