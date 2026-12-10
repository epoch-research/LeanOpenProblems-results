import Submission.PolynomialInterpolation
import Submission.LinearTranscendence
import Submission.ConstructiblePoints

/-!
# Coefficient parameters for bounded-degree polynomials

The coefficients are indexed by `BoundedMonomial n d`, independently of the
field. `paramPolynomialEquiv` identifies this coefficient space with the space
of polynomials of total degree at most `d`; in particular, it is valid in small
positive characteristic as well as in characteristic zero.

Interpolation makes evaluation at at most `d + 1` distinct points surjective.
We give exact finite-field fiber counts, polynomial equations in the combined
coefficient/point coordinates, and a block evaluation matrix. Its surjectivity
is proved, rather than assumed, so vanishing at `e` distinct base-field points
imposes `a * e` independent constraints on `a` coefficient blocks. The resulting
transcendence-degree bound is the coefficient bound used in the generic
polynomial lower-bound argument.
-/

namespace Erdos571Proof

open MvPolynomial

/-- Exponent vectors of monomials of total degree at most `d` in `n` variables. -/
abbrev BoundedMonomial (n d : ℕ) :=
  {e : Fin n →₀ ℕ // e.sum (fun _ k => k) ≤ d}

instance boundedMonomialFinite (n d : ℕ) : Finite (BoundedMonomial n d) := by
  exact (Finsupp.finite_of_degree_le (σ := Fin n) d).to_subtype

noncomputable instance boundedMonomialFintype (n d : ℕ) :
    Fintype (BoundedMonomial n d) := Fintype.ofFinite _

section Coefficients

variable {K : Type*} [CommSemiring K] {n d : ℕ}

/-- The polynomial having the specified bounded-degree coefficient tuple. -/
noncomputable def paramPolynomial (c : BoundedMonomial n d → K) :
    MvPolynomial (Fin n) K :=
  ∑ e, monomial e.val (c e)

/-- Every parameterized polynomial has the advertised total-degree bound. -/
theorem totalDegree_paramPolynomial_le (c : BoundedMonomial n d → K) :
    (paramPolynomial c).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro e _
  exact (totalDegree_monomial_le e.val (c e)).trans e.property

@[simp]
theorem coeff_paramPolynomial (c : BoundedMonomial n d → K)
    (e : BoundedMonomial n d) : coeff e.val (paramPolynomial c) = c e := by
  classical
  simp only [paramPolynomial, coeff_sum, coeff_monomial, Subtype.val_inj]
  simp

/-- Coefficients outside the allowed exponent set vanish. -/
theorem coeff_paramPolynomial_of_not_le (c : BoundedMonomial n d → K)
    (e : Fin n →₀ ℕ) (he : ¬ e.sum (fun _ k => k) ≤ d) :
    coeff e (paramPolynomial c) = 0 := by
  classical
  rw [paramPolynomial, coeff_sum]
  apply Finset.sum_eq_zero
  intro m _
  rw [coeff_monomial, if_neg]
  rintro rfl
  exact he m.property

/-- Expanding all bounded-degree coefficients recovers the polynomial. -/
theorem paramPolynomial_coeff (p : MvPolynomial (Fin n) K)
    (hp : p.totalDegree ≤ d) :
    paramPolynomial (fun e : BoundedMonomial n d => coeff e.val p) = p := by
  classical
  ext e
  by_cases he : e.sum (fun _ k => k) ≤ d
  · exact coeff_paramPolynomial _ (⟨e, he⟩ : BoundedMonomial n d)
  · rw [coeff_paramPolynomial_of_not_le _ e he]
    symm
    apply coeff_eq_zero_of_totalDegree_lt
    exact hp.trans_lt (Nat.lt_of_not_ge he)

/-- Coefficient tuples parameterize polynomials, not just polynomial functions.
In particular this is injective even over a finite field. -/
theorem paramPolynomial_injective :
    Function.Injective (paramPolynomial : (BoundedMonomial n d → K) → _) := by
  intro c c' h
  funext e
  have := congrArg (coeff e.val) h
  simpa only [coeff_paramPolynomial] using this

/-- The parameterization is linear in the coefficients. -/
noncomputable def paramPolynomialLinear :
    (BoundedMonomial n d → K) →ₗ[K] MvPolynomial (Fin n) K where
  toFun := paramPolynomial
  map_add' c c' := by
    simp [paramPolynomial, map_add, Finset.sum_add_distrib]
  map_smul' r c := by
    simp [paramPolynomial, Finset.smul_sum, smul_monomial]

@[simp]
theorem paramPolynomialLinear_apply (c : BoundedMonomial n d → K) :
    paramPolynomialLinear c = paramPolynomial c := rfl

/-- The full coefficient-space equivalence, valid over every commutative semiring. -/
noncomputable def paramPolynomialEquiv (n d : ℕ) (K : Type*) [CommSemiring K] :
    (BoundedMonomial n d → K) ≃ₗ[K] restrictTotalDegree (Fin n) K d where
  toFun c := ⟨paramPolynomial c,
    (mem_restrictTotalDegree _ _ _).mpr (totalDegree_paramPolynomial_le c)⟩
  invFun p e := coeff e.val (p : MvPolynomial (Fin n) K)
  left_inv c := by ext e; exact coeff_paramPolynomial c e
  right_inv p := by
    apply Subtype.ext
    exact paramPolynomial_coeff (p : MvPolynomial (Fin n) K)
      ((mem_restrictTotalDegree (Fin n) d _).mp p.property)
  map_add' c c' := by
    apply Subtype.ext
    exact paramPolynomialLinear.map_add c c'
  map_smul' r c := by
    apply Subtype.ext
    exact paramPolynomialLinear.map_smul r c

@[simp]
theorem coe_paramPolynomialEquiv (c : BoundedMonomial n d → K) :
    (paramPolynomialEquiv n d K c : MvPolynomial (Fin n) K) = paramPolynomial c := rfl

@[simp]
theorem paramPolynomialEquiv_symm_apply (p : restrictTotalDegree (Fin n) K d)
    (e : BoundedMonomial n d) :
    (paramPolynomialEquiv n d K).symm p e = coeff e.val (p : MvPolynomial (Fin n) K) := rfl

/-- The monomial basis of bounded-total-degree polynomials. -/
noncomputable def paramBasis (n d : ℕ) (K : Type*) [CommSemiring K] :
    Module.Basis (BoundedMonomial n d) K (restrictTotalDegree (Fin n) K d) :=
  (Pi.basisFun K (BoundedMonomial n d)).map (paramPolynomialEquiv n d K)

@[simp]
theorem coe_paramBasis (e : BoundedMonomial n d) :
    (paramBasis n d K e : MvPolynomial (Fin n) K) = monomial e.val 1 := by
  classical
  simp [paramBasis, paramPolynomialEquiv, paramPolynomial, Pi.basisFun_apply,
    Pi.single_apply, apply_ite]

/-- Evaluation is the familiar sum of coefficients times monomial values. -/
theorem eval_paramPolynomial (c : BoundedMonomial n d → K) (x : Fin n → K) :
    eval x (paramPolynomial c) = ∑ e, c e * ∏ j, x j ^ e.val j := by
  simp only [paramPolynomial, map_sum, eval_monomial]
  congr 1
  ext e
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

/-- Change of coefficient ring commutes with the parameterization. -/
@[simp]
theorem map_paramPolynomial {L : Type*} [CommSemiring L] (f : K →+* L)
    (c : BoundedMonomial n d → K) :
    MvPolynomial.map f (paramPolynomial c) = paramPolynomial (fun e => f (c e)) := by
  simp [paramPolynomial]

end Coefficients

section Evaluation

variable {K ι : Type*} [Field K] {n d : ℕ}

/-- Simultaneous evaluation, directly on the coefficient tuple. -/
noncomputable def paramEvaluation (x : ι → Fin n → K) (d : ℕ) :
    (BoundedMonomial n d → K) →ₗ[K] (ι → K) :=
  (boundedEvaluation x d).comp (paramPolynomialEquiv n d K).toLinearMap

@[simp]
theorem paramEvaluation_apply (x : ι → Fin n → K) (d : ℕ)
    (c : BoundedMonomial n d → K) (i : ι) :
    paramEvaluation x d c i = eval (x i) (paramPolynomial c) := rfl

/-- The dimension is the number of bounded monomials, in every characteristic. -/
theorem finrank_restrictTotalDegree_eq_card (n d : ℕ) (K : Type*) [Field K] :
    Module.finrank K (restrictTotalDegree (Fin n) K d) =
      Fintype.card (BoundedMonomial n d) := by
  rw [← (paramPolynomialEquiv n d K).finrank_eq, Module.finrank_pi]

variable [Fintype ι]

/-- Interpolation transferred through the coefficient-space equivalence. -/
theorem paramEvaluation_surjective (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    Function.Surjective (paramEvaluation x d) :=
  (boundedEvaluation_surjective x hx hd).comp (paramPolynomialEquiv n d K).surjective

/-- The `d + 1` formulation of the interpolation threshold. -/
theorem paramEvaluation_surjective_of_card_le (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι ≤ d + 1) :
    Function.Surjective (paramEvaluation x d) :=
  paramEvaluation_surjective x hx (by omega)

theorem paramEvaluation_range_eq_top (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    (paramEvaluation x d).range = ⊤ :=
  LinearMap.range_eq_top.mpr (paramEvaluation_surjective x hx hd)

theorem finrank_paramEvaluation_range (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    Module.finrank K (paramEvaluation x d).range = Fintype.card ι := by
  rw [paramEvaluation_range_eq_top x hx hd, finrank_top, Module.finrank_pi]

theorem finrank_paramEvaluation_ker_add_card (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    Module.finrank K (paramEvaluation x d).ker + Fintype.card ι =
      Fintype.card (BoundedMonomial n d) := by
  have h := (paramEvaluation x d).finrank_range_add_finrank_ker
  rw [finrank_paramEvaluation_range x hx hd, Module.finrank_pi] at h
  omega

theorem finrank_paramEvaluation_ker (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    Module.finrank K (paramEvaluation x d).ker =
      Fintype.card (BoundedMonomial n d) - Fintype.card ι := by
  have h := finrank_paramEvaluation_ker_add_card x hx hd
  omega

theorem card_le_card_boundedMonomial (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    Fintype.card ι ≤ Fintype.card (BoundedMonomial n d) := by
  have h := finrank_paramEvaluation_ker_add_card x hx hd
  omega

omit [Fintype ι] in
theorem paramEvaluation_eq_iff (x : ι → Fin n → K) (d : ℕ)
    (c : BoundedMonomial n d → K) (y : ι → K) :
    paramEvaluation x d c = y ↔ ∀ i, eval (x i) (paramPolynomial c) = y i := by
  simp only [funext_iff, paramEvaluation_apply]

omit [Fintype ι] in
@[simp]
theorem mem_paramEvaluation_ker (x : ι → Fin n → K) (d : ℕ)
    (c : BoundedMonomial n d → K) :
    c ∈ (paramEvaluation x d).ker ↔ ∀ i, eval (x i) (paramPolynomial c) = 0 := by
  rw [LinearMap.mem_ker, paramEvaluation_eq_iff]
  rfl

/-- Every evaluation fiber is a translate of the kernel. -/
noncomputable def paramEvaluationFiberEquivKer (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) (y : ι → K) :
    {c : BoundedMonomial n d → K // ∀ i, eval (x i) (paramPolynomial c) = y i} ≃
      (paramEvaluation x d).ker :=
  (Equiv.subtypeEquivRight fun c => (paramEvaluation_eq_iff x d c y).symm).trans
    (AddMonoidHom.fiberEquivKerOfSurjective
      (f := (paramEvaluation x d).toAddMonoidHom)
      (paramEvaluation_surjective x hx hd) y)

theorem natCard_paramEvaluation_fiber_eq_kernel (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) (y : ι → K) :
    Nat.card {c : BoundedMonomial n d → K //
      ∀ i, eval (x i) (paramPolynomial c) = y i} =
        Nat.card (paramEvaluation x d).ker :=
  Nat.card_congr (paramEvaluationFiberEquivKer x hx hd y)

variable [Fintype K]

omit [Field K] in
/-- There are exactly `q ^ L` coefficient tuples, where `L` is the monomial count. -/
theorem natCard_paramCoefficients (n d : ℕ) :
    Nat.card (BoundedMonomial n d → K) =
      Fintype.card K ^ Fintype.card (BoundedMonomial n d) := by
  classical
  simp [Nat.card_eq_fintype_card]

/-- Exact size of every evaluation fiber over a finite field. -/
theorem natCard_paramEvaluation_fiber_eq_pow (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) (y : ι → K) :
    Nat.card {c : BoundedMonomial n d → K //
      ∀ i, eval (x i) (paramPolynomial c) = y i} =
        Fintype.card K ^ (Fintype.card (BoundedMonomial n d) - Fintype.card ι) := by
  rw [natCard_paramEvaluation_fiber_eq_kernel x hx hd y,
    Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card,
    finrank_paramEvaluation_ker x hx hd]

/-- Uniform fibers: the fiber size times the number of value tuples is the
number of coefficient tuples. -/
theorem natCard_paramEvaluation_fiber_mul_card (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) (y : ι → K) :
    Nat.card {c : BoundedMonomial n d → K //
      ∀ i, eval (x i) (paramPolynomial c) = y i} *
        Fintype.card K ^ Fintype.card ι = Nat.card (BoundedMonomial n d → K) := by
  rw [natCard_paramEvaluation_fiber_eq_pow x hx hd y,
    ← pow_add, Nat.sub_add_cancel (card_le_card_boundedMonomial x hx hd),
    natCard_paramCoefficients]

/-- The uniform counting identity for simultaneous vanishing. -/
theorem natCard_paramVanishing_mul_card (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    Nat.card {c : BoundedMonomial n d → K //
      ∀ i, eval (x i) (paramPolynomial c) = 0} *
        Fintype.card K ^ Fintype.card ι = Nat.card (BoundedMonomial n d → K) := by
  simpa only [Pi.zero_apply] using natCard_paramEvaluation_fiber_mul_card x hx hd (0 : ι → K)

end Evaluation

/-- The coefficient indices for `a` independent polynomials. -/
abbrev PolynomialCoeffIndex (a n d : ℕ) := Fin a × BoundedMonomial n d

@[simp]
theorem card_polynomialCoeffIndex (a n d : ℕ) :
    Fintype.card (PolynomialCoeffIndex a n d) =
      a * Fintype.card (BoundedMonomial n d) := by
  simp only [Fintype.card_prod, Fintype.card_fin]

section Blocks

variable {K ι : Type*} [CommSemiring K] {a n d : ℕ}

/-- A block of `a` polynomials, with disjoint coefficient coordinates. -/
noncomputable def paramPolynomials (a n d : ℕ) (c : PolynomialCoeffIndex a n d → K) :
    Fin a → MvPolynomial (Fin n) K :=
  fun i => paramPolynomial (fun e => c (i, e))

theorem totalDegree_paramPolynomials_le (c : PolynomialCoeffIndex a n d → K) (i : Fin a) :
    (paramPolynomials a n d c i).totalDegree ≤ d :=
  totalDegree_paramPolynomial_le _

@[simp]
theorem coeff_paramPolynomials (c : PolynomialCoeffIndex a n d → K)
    (i : Fin a) (e : BoundedMonomial n d) :
    coeff e.val (paramPolynomials a n d c i) = c (i, e) :=
  coeff_paramPolynomial _ _

/-- Every tuple of bounded-degree polynomials is represented by its coefficients. -/
theorem paramPolynomials_coeff (p : Fin a → MvPolynomial (Fin n) K)
    (hp : ∀ i, (p i).totalDegree ≤ d) :
    paramPolynomials a n d (fun j => coeff j.2.val (p j.1)) = p := by
  funext i
  exact paramPolynomial_coeff (p i) (hp i)

theorem paramPolynomials_injective :
    Function.Injective (paramPolynomials a n d (K := K)) := by
  intro c c' h
  funext j
  have := congrArg (fun p : Fin a → MvPolynomial (Fin n) K => coeff j.2.val (p j.1)) h
  simpa only [coeff_paramPolynomials] using this

theorem eval_paramPolynomials (c : PolynomialCoeffIndex a n d → K)
    (i : Fin a) (x : Fin n → K) :
    eval x (paramPolynomials a n d c i) = ∑ e, c (i, e) * ∏ j, x j ^ e.val j :=
  eval_paramPolynomial _ _

@[simp]
theorem map_paramPolynomials {L : Type*} [CommSemiring L] (f : K →+* L)
    (c : PolynomialCoeffIndex a n d → K) (i : Fin a) :
    MvPolynomial.map f (paramPolynomials a n d c i) =
      paramPolynomials a n d (fun j => f (c j)) i :=
  map_paramPolynomial f _

/-- The scalar evaluation matrix: its entries are monomial values. -/
def paramEvaluationMatrix (x : ι → Fin n → K) (d : ℕ) :
    Matrix ι (BoundedMonomial n d) K :=
  fun j e => ∏ k, x j k ^ e.val k

/-- The block-diagonal evaluation matrix, one independent block per polynomial. -/
def paramBlockEvaluationMatrix (a : ℕ) (x : ι → Fin n → K) (d : ℕ) :
    Matrix (Fin a × ι) (PolynomialCoeffIndex a n d) K :=
  fun j e => if j.1 = e.1 then paramEvaluationMatrix x d j.2 e.2 else 0

/-- The rows remain the evaluation equations after any change of coefficient ring.
In particular this identifies the base-field linear constraints in an extension. -/
theorem paramBlockEvaluationMatrix_sum_mul {R : Type*} [CommSemiring R]
    (f : R →+* K) (x : ι → Fin n → R) (c : PolynomialCoeffIndex a n d → K)
    (j : Fin a × ι) :
    (∑ e, f (paramBlockEvaluationMatrix a x d j e) * c e) =
      eval (fun k => f (x j.2 k)) (paramPolynomials a n d c j.1) := by
  classical
  simp [paramBlockEvaluationMatrix, paramEvaluationMatrix, Fintype.sum_prod_type,
    apply_ite, Finset.sum_ite_irrel, eval_paramPolynomials, mul_comm]

end Blocks

section BlockEvaluation

variable {K ι : Type*} [Field K] {a n d : ℕ}

/-- All evaluations of a block, as a linear map from the full coefficient tuple. -/
noncomputable def paramBlockEvaluation (a : ℕ) (x : ι → Fin n → K) (d : ℕ) :
    (PolynomialCoeffIndex a n d → K) →ₗ[K] (Fin a × ι → K) where
  toFun c j := eval (x j.2) (paramPolynomials a n d c j.1)
  map_add' c c' := by
    funext j
    exact congrFun ((paramEvaluation x d).map_add
      (fun e => c (j.1, e)) (fun e => c' (j.1, e))) j.2
  map_smul' r c := by
    funext j
    exact congrFun ((paramEvaluation x d).map_smul r (fun e => c (j.1, e))) j.2

@[simp]
theorem paramBlockEvaluation_apply (x : ι → Fin n → K)
    (c : PolynomialCoeffIndex a n d → K) (i : Fin a) (j : ι) :
    paramBlockEvaluation a x d c (i, j) = eval (x j) (paramPolynomials a n d c i) := rfl

/-- The explicit matrix really represents evaluation on the coefficient space. -/
@[simp]
theorem paramEvaluationMatrix_mulVecLin (x : ι → Fin n → K) (d : ℕ) :
    (paramEvaluationMatrix x d).mulVecLin = paramEvaluation x d := by
  apply LinearMap.ext
  intro c
  funext j
  change (∑ e, paramEvaluationMatrix x d j e * c e) = eval (x j) (paramPolynomial c)
  simp [paramEvaluationMatrix, eval_paramPolynomial, mul_comm]

@[simp]
theorem paramBlockEvaluationMatrix_mulVecLin (a : ℕ) (x : ι → Fin n → K) (d : ℕ) :
    (paramBlockEvaluationMatrix a x d).mulVecLin = paramBlockEvaluation a x d := by
  apply LinearMap.ext
  intro c
  funext j
  change (∑ e, paramBlockEvaluationMatrix a x d j e * c e) =
    eval (x j.2) (paramPolynomials a n d c j.1)
  simpa only [RingHom.id_apply] using
    paramBlockEvaluationMatrix_sum_mul (RingHom.id K) x c j

theorem paramBlockEvaluation_eq_iff (x : ι → Fin n → K)
    (c : PolynomialCoeffIndex a n d → K) (y : Fin a × ι → K) :
    paramBlockEvaluation a x d c = y ↔
      ∀ i j, eval (x j) (paramPolynomials a n d c i) = y (i, j) := by
  simp only [funext_iff, Prod.forall, paramBlockEvaluation_apply]

@[simp]
theorem mem_paramBlockEvaluation_ker (x : ι → Fin n → K)
    (c : PolynomialCoeffIndex a n d → K) :
    c ∈ (paramBlockEvaluation a x d).ker ↔
      ∀ i j, eval (x j) (paramPolynomials a n d c i) = 0 := by
  rw [LinearMap.mem_ker, paramBlockEvaluation_eq_iff]
  rfl

variable [Fintype ι]

/-- Surjectivity is proved block by block using interpolation, with no restriction
on the cardinality or characteristic of the field. -/
theorem paramBlockEvaluation_surjective (a : ℕ) (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    Function.Surjective (paramBlockEvaluation a x d) := by
  intro y
  choose c hc using fun i : Fin a =>
    paramEvaluation_surjective x hx hd (fun j => y (i, j))
  refine ⟨fun e => c e.1 e.2, ?_⟩
  funext j
  exact congrFun (hc j.1) j.2

theorem paramBlockEvaluation_surjective_of_card_le (a : ℕ) (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι ≤ d + 1) :
    Function.Surjective (paramBlockEvaluation a x d) :=
  paramBlockEvaluation_surjective a x hx (by omega)

/-- The block matrix is surjective; this is the independence of all `a * e`
coefficient constraints, not an additional hypothesis. -/
theorem paramBlockEvaluationMatrix_surjective (a : ℕ) (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    Function.Surjective (paramBlockEvaluationMatrix a x d).mulVecLin := by
  rw [paramBlockEvaluationMatrix_mulVecLin]
  exact paramBlockEvaluation_surjective a x hx hd

theorem paramBlockEvaluation_range_eq_top (a : ℕ) (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    (paramBlockEvaluation a x d).range = ⊤ :=
  LinearMap.range_eq_top.mpr (paramBlockEvaluation_surjective a x hx hd)

theorem finrank_paramBlockEvaluation_range (a : ℕ) (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    Module.finrank K (paramBlockEvaluation a x d).range = a * Fintype.card ι := by
  rw [paramBlockEvaluation_range_eq_top a x hx hd, finrank_top, Module.finrank_pi,
    Fintype.card_prod, Fintype.card_fin]

/-- The rank of the block evaluation matrix is exactly the number of equations. -/
theorem rank_paramBlockEvaluationMatrix (a : ℕ) (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    (paramBlockEvaluationMatrix a x d).rank = a * Fintype.card ι := by
  rw [Matrix.rank, paramBlockEvaluationMatrix_mulVecLin,
    finrank_paramBlockEvaluation_range a x hx hd]

theorem finrank_paramBlockEvaluation_ker_add_card (a : ℕ) (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    Module.finrank K (paramBlockEvaluation a x d).ker + a * Fintype.card ι =
      a * Fintype.card (BoundedMonomial n d) := by
  have h := (paramBlockEvaluation a x d).finrank_range_add_finrank_ker
  rw [finrank_paramBlockEvaluation_range a x hx hd, Module.finrank_pi,
    card_polynomialCoeffIndex] at h
  omega

theorem finrank_paramBlockEvaluation_ker (a : ℕ) (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    Module.finrank K (paramBlockEvaluation a x d).ker =
      a * Fintype.card (BoundedMonomial n d) - a * Fintype.card ι := by
  have h := finrank_paramBlockEvaluation_ker_add_card a x hx hd
  omega

/-- Translation identifies each block evaluation fiber with the kernel. -/
noncomputable def paramBlockEvaluationFiberEquivKer (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) (y : Fin a × ι → K) :
    {c : PolynomialCoeffIndex a n d → K //
      ∀ i j, eval (x j) (paramPolynomials a n d c i) = y (i, j)} ≃
        (paramBlockEvaluation a x d).ker :=
  (Equiv.subtypeEquivRight fun c => (paramBlockEvaluation_eq_iff x c y).symm).trans
    (AddMonoidHom.fiberEquivKerOfSurjective
      (f := (paramBlockEvaluation a x d).toAddMonoidHom)
      (paramBlockEvaluation_surjective a x hx hd) y)

theorem natCard_paramBlockEvaluation_fiber_eq_kernel (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) (y : Fin a × ι → K) :
    Nat.card {c : PolynomialCoeffIndex a n d → K //
      ∀ i j, eval (x j) (paramPolynomials a n d c i) = y (i, j)} =
        Nat.card (paramBlockEvaluation a x d).ker :=
  Nat.card_congr (paramBlockEvaluationFiberEquivKer x hx hd y)

variable [Fintype K]

omit [Field K] in
/-- Exact number of coefficient tuples in a block over a finite field. -/
theorem natCard_paramBlockCoefficients (a n d : ℕ) :
    Nat.card (PolynomialCoeffIndex a n d → K) =
      Fintype.card K ^ (a * Fintype.card (BoundedMonomial n d)) := by
  classical
  simp [Nat.card_eq_fintype_card]

/-- All block evaluation vectors occur equally often, with this exact fiber size. -/
theorem natCard_paramBlockEvaluation_fiber_eq_pow (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) (y : Fin a × ι → K) :
    Nat.card {c : PolynomialCoeffIndex a n d → K //
      ∀ i j, eval (x j) (paramPolynomials a n d c i) = y (i, j)} =
        Fintype.card K ^
          (a * Fintype.card (BoundedMonomial n d) - a * Fintype.card ι) := by
  rw [natCard_paramBlockEvaluation_fiber_eq_kernel x hx hd y,
    Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card,
    finrank_paramBlockEvaluation_ker a x hx hd]

/-- Uniform block evaluations, expressed without division. -/
theorem natCard_paramBlockEvaluation_fiber_mul_card (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) (y : Fin a × ι → K) :
    Nat.card {c : PolynomialCoeffIndex a n d → K //
      ∀ i j, eval (x j) (paramPolynomials a n d c i) = y (i, j)} *
        Fintype.card K ^ (a * Fintype.card ι) = Nat.card (PolynomialCoeffIndex a n d → K) := by
  rw [natCard_paramBlockEvaluation_fiber_eq_pow x hx hd y, ← pow_add,
    Nat.sub_add_cancel (Nat.mul_le_mul_left a (card_le_card_boundedMonomial x hx hd)),
    natCard_paramBlockCoefficients]

theorem natCard_paramBlockVanishing_mul_card (x : ι → Fin n → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    Nat.card {c : PolynomialCoeffIndex a n d → K //
      ∀ i j, eval (x j) (paramPolynomials a n d c i) = 0} *
        Fintype.card K ^ (a * Fintype.card ι) = Nat.card (PolynomialCoeffIndex a n d → K) := by
  simpa only [Pi.zero_apply] using
    natCard_paramBlockEvaluation_fiber_mul_card x hx hd (0 : Fin a × ι → K)

end BlockEvaluation

section PolynomialEquations

variable {K σ : Type*} [CommSemiring K]

/-- Universal evaluation in combined variables: the left variables are all the
coefficients, and `v` selects the point coordinates from the right variables.
Coordinates may be reused, as happens for edge pairs sharing a vertex. -/
noncomputable def paramEvaluationPolynomial (a n d : ℕ) (i : Fin a) (v : Fin n → σ) :
    MvPolynomial (PolynomialCoeffIndex a n d ⊕ σ) K :=
  ∑ e : BoundedMonomial n d,
    X (Sum.inl (i, e)) * ∏ k, X (Sum.inr (v k)) ^ e.val k

/-- Universal evaluation specializes to evaluation of the parameterized polynomial. -/
@[simp]
theorem eval_paramEvaluationPolynomial {a n d : ℕ} (i : Fin a) (v : Fin n → σ)
    (z : PolynomialCoeffIndex a n d ⊕ σ → K) :
    eval z (paramEvaluationPolynomial a n d i v) =
      eval (fun k => z (Sum.inr (v k)))
        (paramPolynomials a n d (fun j => z (Sum.inl j)) i) := by
  simp [paramEvaluationPolynomial, eval_paramPolynomials]

/-- A convenient specialization to a coefficient tuple and a point-coordinate tuple. -/
theorem eval_paramEvaluationPolynomial_sumElim {a n d : ℕ} (i : Fin a)
    (v : Fin n → σ) (c : PolynomialCoeffIndex a n d → K) (x : σ → K) :
    eval (Sum.elim c x) (paramEvaluationPolynomial a n d i v) =
      eval (fun k => x (v k)) (paramPolynomials a n d c i) := by
  simp

end PolynomialEquations

section ConstructibleEquations

variable {K σ ι : Type*} [Field K] [Finite ι]

/-- Finite families of parameterized polynomial evaluation equations are
constructible in the combined coefficient and point coordinates, over any field. -/
theorem isPointConstructible_paramPolynomials_eq (a n d : ℕ)
    (v : ι → Fin n → σ) (y : Fin a → ι → K) :
    IsPointConstructible {z : PolynomialCoeffIndex a n d ⊕ σ → K |
      ∀ i j, eval (fun k => z (Sum.inr (v j k)))
        (paramPolynomials a n d (fun e => z (Sum.inl e)) i) = y i j} := by
  have h : IsPointConstructible
      (⋂ i : Fin a, ⋂ j : ι,
        {z | eval z (paramEvaluationPolynomial a n d i (v j)) = y i j}) :=
    IsPointConstructible.iInter fun i => IsPointConstructible.iInter fun j => by
      simpa only [eval_C] using
        IsPointConstructible.eq (paramEvaluationPolynomial a n d i (v j)) (C (y i j))
  convert h using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, eval_paramEvaluationPolynomial]

/-- The simultaneous vanishing equations used for an algebraic graph family. -/
theorem isPointConstructible_paramPolynomials_zero (a n d : ℕ)
    (v : ι → Fin n → σ) :
    IsPointConstructible {z : PolynomialCoeffIndex a n d ⊕ σ → K |
      ∀ i j, eval (fun k => z (Sum.inr (v j k)))
        (paramPolynomials a n d (fun e => z (Sum.inl e)) i) = 0} :=
  isPointConstructible_paramPolynomials_eq a n d v (fun _ _ => 0)

/-- In particular all evaluations at an independently varying finite family of
points are polynomial equations in the coefficients and the point coordinates. -/
theorem isPointConstructible_paramPolynomials_pointFamily (a n d : ℕ) :
    IsPointConstructible {z : PolynomialCoeffIndex a n d ⊕ (ι × Fin n) → K |
      ∀ i j, eval (fun k => z (Sum.inr (j, k)))
        (paramPolynomials a n d (fun e => z (Sum.inl e)) i) = 0} :=
  isPointConstructible_paramPolynomials_zero a n d (fun j k => (j, k))

end ConstructibleEquations

section CoefficientConstraints

variable {E₀ K ι : Type*} [Field E₀] [Field K] [Algebra E₀ K]
  [Fintype ι] {a n d : ℕ}

/-- Vanishing at distinct base-field points leaves a generating set of size at
most the number of coefficients minus the number of block evaluation equations. -/
theorem exists_finset_adjoin_eq_of_paramPolynomials_vanish
    (x : ι → Fin n → E₀) (hx : Function.Injective x)
    (hd : Fintype.card ι - 1 ≤ d) (c : PolynomialCoeffIndex a n d → K)
    (hc : ∀ i j, eval (fun k => algebraMap E₀ K (x j k))
      (paramPolynomials a n d c i) = 0) :
    ∃ S : Finset K,
      S.card ≤ a * Fintype.card (BoundedMonomial n d) - a * Fintype.card ι ∧
        IntermediateField.adjoin E₀ (S : Set K) =
          IntermediateField.adjoin E₀ (Set.range c) := by
  have h := exists_finset_adjoin_eq_of_linear_constraints c
    (paramBlockEvaluationMatrix a x d) (paramBlockEvaluationMatrix_surjective a x hx hd)
    (fun j => (paramBlockEvaluationMatrix_sum_mul (algebraMap E₀ K) x c j).trans
      (hc j.1 j.2))
  simpa only [card_polynomialCoeffIndex, Fintype.card_prod, Fintype.card_fin] using h

/-- The generic coefficient bound. The block evaluation matrix has full rank
by interpolation; no independence of the coefficients over `E₀` is assumed.
The natural-number subtraction is performed before casting to `Cardinal`. -/
theorem trdeg_adjoin_coefficients_le_of_paramPolynomials_vanish
    (x : ι → Fin n → E₀) (hx : Function.Injective x)
    (hd : Fintype.card ι - 1 ≤ d) (c : PolynomialCoeffIndex a n d → K)
    (hc : ∀ i j, eval (fun k => algebraMap E₀ K (x j k))
      (paramPolynomials a n d c i) = 0) :
    Algebra.trdeg E₀ (IntermediateField.adjoin E₀ (Set.range c)) ≤
      ((a * Fintype.card (BoundedMonomial n d) - a * Fintype.card ι : ℕ) : Cardinal) := by
  have h := trdeg_adjoin_range_le_of_linear_constraints c
    (paramBlockEvaluationMatrix a x d) (paramBlockEvaluationMatrix_surjective a x hx hd)
    (fun j => (paramBlockEvaluationMatrix_sum_mul (algebraMap E₀ K) x c j).trans
      (hc j.1 j.2))
  simpa only [card_polynomialCoeffIndex, Fintype.card_prod, Fintype.card_fin] using h

omit [Fintype ι] in
/-- The `Fin e` / `e ≤ d + 1` form of the generic coefficient bound:
`trdeg E₀ E₀(c) ≤ M - a * e`, where `M = a * card (BoundedMonomial n d)`. -/
theorem genericCoeffLower {e : ℕ} (x : Fin e → Fin n → E₀)
    (hx : Function.Injective x) (hd : e ≤ d + 1)
    (c : PolynomialCoeffIndex a n d → K)
    (hc : ∀ i j, eval (fun k => algebraMap E₀ K (x j k))
      (paramPolynomials a n d c i) = 0) :
    Algebra.trdeg E₀ (IntermediateField.adjoin E₀ (Set.range c)) ≤
      ((a * Fintype.card (BoundedMonomial n d) - a * e : ℕ) : Cardinal) := by
  have hd' : Fintype.card (Fin e) - 1 ≤ d := by simp only [Fintype.card_fin]; omega
  simpa only [Fintype.card_fin] using
    trdeg_adjoin_coefficients_le_of_paramPolynomials_vanish x hx hd' c hc

end CoefficientConstraints

end Erdos571Proof
