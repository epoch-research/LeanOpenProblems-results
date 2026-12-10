import FormalConjecturesUtil

/-! Interpolation and finite-field evaluation for the random algebraic method. -/

namespace Erdos571.Interpolation12

open MvPolynomial Finset

variable {σ K : Type*} [Field K]

/-- Two distinct affine points are separated by a polynomial of degree at most one. -/
theorem exists_linear_separator (x y : σ → K) (hxy : x ≠ y) :
    ∃ p : MvPolynomial σ K,
      p.totalDegree ≤ 1 ∧ eval x p = 1 ∧ eval y p = 0 := by
  classical
  have hcoord : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  obtain ⟨i, hi⟩ := hcoord
  refine ⟨C ((x i - y i)⁻¹) * (X i - C (y i)), ?_, ?_, ?_⟩
  · calc
      _ ≤ (C ((x i - y i)⁻¹) : MvPolynomial σ K).totalDegree +
          (X i - C (y i)).totalDegree := totalDegree_mul _ _
      _ ≤ 1 := by simpa using totalDegree_sub_C_le (X i : MvPolynomial σ K) (y i)
  · simp [sub_ne_zero.mpr hi]
  · simp

/-- A point can be separated from a finite set by a polynomial whose degree is
at most the cardinality of the set. -/
theorem exists_finite_separator (s : Finset (σ → K)) (x : σ → K) (hx : x ∉ s) :
    ∃ p : MvPolynomial σ K,
      p.totalDegree ≤ s.card ∧ eval x p = 1 ∧ ∀ y ∈ s, eval y p = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp, by simp⟩
  | @insert y s hys ih =>
    simp only [mem_insert, not_or] at hx
    have hxy : x ≠ y := hx.1
    have hxs : x ∉ s := hx.2
    obtain ⟨p, hp, hpx, hps⟩ := ih hxs
    obtain ⟨q, hq, hqx, hqy⟩ := exists_linear_separator x y hxy
    refine ⟨q * p, ?_, by simp [hqx, hpx], ?_⟩
    · calc
        (q * p).totalDegree ≤ q.totalDegree + p.totalDegree := totalDegree_mul _ _
        _ ≤ 1 + s.card := Nat.add_le_add hq hp
        _ = (insert y s).card := by rw [card_insert_of_notMem hys]; omega
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simp [hqy]
      · simp [hps z hz]

/-- Multivariate Lagrange interpolation at distinct points. Unlike a
one-coordinate interpolation argument, this has no lower bound on the field size. -/
theorem exists_mvPolynomial_interpolant {ι : Type*} [Fintype ι]
    (x : ι → σ → K) (hx : Function.Injective x) (y : ι → K) :
    ∃ p : MvPolynomial σ K,
      p.totalDegree ≤ Fintype.card ι - 1 ∧ ∀ i, eval (x i) p = y i := by
  classical
  have hb : ∀ i : ι, ∃ p : MvPolynomial σ K,
      p.totalDegree ≤ Fintype.card ι - 1 ∧
      ∀ j, eval (x j) p = if j = i then 1 else 0 := by
    intro i
    let s : Finset (σ → K) := (univ.erase i).image x
    have hi : x i ∉ s := by
      simp only [s, mem_image, mem_erase, mem_univ, and_true, not_exists, not_and]
      intro j hji hji'
      exact hji (hx hji')
    obtain ⟨p, hp, hpi, hpz⟩ := exists_finite_separator s (x i) hi
    refine ⟨p, ?_, ?_⟩
    · exact hp.trans <| (card_image_le.trans_eq (by simp) : s.card ≤ Fintype.card ι - 1)
    · intro j
      by_cases hji : j = i
      · simpa [hji] using hpi
      · simp only [if_neg hji]
        exact hpz (x j) (mem_image.mpr ⟨j, by simp [hji], rfl⟩)
  choose b hbdeg hbeval using hb
  refine ⟨∑ i, C (y i) * b i, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro i hi
    calc
      _ ≤ (C (y i) : MvPolynomial σ K).totalDegree + (b i).totalDegree :=
        totalDegree_mul _ _
      _ ≤ Fintype.card ι - 1 := by simpa using hbdeg i
  · intro j
    simp [hbeval]

/-- Simultaneous evaluation on the vector space of bounded-total-degree polynomials. -/
noncomputable def polynomialEvaluation {ι : Type*} (x : ι → σ → K) (d : ℕ) :
    restrictTotalDegree σ K d →ₗ[K] (ι → K) where
  toFun p i := eval (x i) p
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp [smul_eval]

@[simp]
theorem polynomialEvaluation_apply {ι : Type*} (x : ι → σ → K) (d : ℕ)
    (p : restrictTotalDegree σ K d) (i : ι) :
    polynomialEvaluation x d p i = eval (x i) p := rfl

/-- Evaluation at `m` distinct points is surjective when the allowed total degree is
at least `m - 1`. -/
theorem polynomialEvaluation_surjective {ι : Type*} [Fintype ι]
    (x : ι → σ → K) (hx : Function.Injective x) (d : ℕ)
    (hd : Fintype.card ι - 1 ≤ d) :
    Function.Surjective (polynomialEvaluation x d) := by
  intro y
  obtain ⟨p, hp, hpy⟩ := exists_mvPolynomial_interpolant x hx y
  refine ⟨⟨p, (mem_restrictTotalDegree σ d p).mpr (hp.trans hd)⟩, ?_⟩
  exact funext hpy

noncomputable instance boundedPolynomialFintype [Finite σ] [Finite K] (d : ℕ) :
    Fintype (restrictTotalDegree σ K d) := by
  haveI := Module.finite_of_finite K (M := restrictTotalDegree σ K d)
  exact Fintype.ofFinite _

open scoped Classical in
/-- A surjective homomorphism between finite additive groups has equally sized fibers. -/
theorem card_fiber_mul_card_codomain {A B : Type*}
    [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
    (f : A →+ B) (hf : Function.Surjective f) (y : B) :
    Fintype.card {a : A // f a = y} * Fintype.card B = Fintype.card A := by
  classical
  have heq (b : B) : #{a : A | f a = b} = #{a : A | f a = y} :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf y)
  have hsum : Fintype.card A = ∑ b : B, #{a : A | f a = b} := by
    simpa using (Finset.sum_card_fiberwise_eq_card_filter
      (univ : Finset A) (univ : Finset B) (f : A → B)).symm
  rw [hsum]
  simp [heq, Fintype.card_subtype, mul_comm]

open scoped Classical in
/-- Exact counting form of independence of evaluations of a uniformly chosen polynomial. -/
theorem card_polynomial_evaluation_fiber [Finite σ] [Fintype K]
    {ι : Type*} [Fintype ι] (x : ι → σ → K) (hx : Function.Injective x)
    (d : ℕ) (hd : Fintype.card ι - 1 ≤ d) (y : ι → K) :
    Fintype.card {p : restrictTotalDegree σ K d // ∀ i, eval (x i) p = y i} *
      Fintype.card K ^ Fintype.card ι = Fintype.card (restrictTotalDegree σ K d) := by
  have h := card_fiber_mul_card_codomain
    (polynomialEvaluation x d).toAddMonoidHom
    (polynomialEvaluation_surjective x hx d hd) y
  simpa only [LinearMap.toAddMonoidHom_coe, _root_.funext_iff,
    polynomialEvaluation_apply, Fintype.card_fun] using h

open scoped Classical in
/-- The joint distribution of evaluation at distinct points is uniform.
In particular, simultaneous vanishing at `m` specified points has probability `q⁻ᵐ`.
No assumption `q > (m.choose 2)` is necessary. -/
theorem uniform_polynomial_evaluation_probability [Finite σ] [Fintype K]
    {ι : Type*} [Fintype ι] (x : ι → σ → K) (hx : Function.Injective x)
    (d : ℕ) (hd : Fintype.card ι - 1 ≤ d) (y : ι → K) :
    (PMF.uniformOfFintype (restrictTotalDegree σ K d)).toOuterMeasure
        {p | ∀ i, eval (x i) p = y i} =
      ((Fintype.card K : ENNReal) ^ Fintype.card ι)⁻¹ := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  have hq : (Fintype.card K : ENNReal) ^ Fintype.card ι ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast (Fintype.card_ne_zero (α := K)))
  have hp : (Fintype.card (restrictTotalDegree σ K d) : ENNReal) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := restrictTotalDegree σ K d))
  have hcount := card_polynomial_evaluation_fiber x hx d hd y
  have heq :
      (Fintype.card {p : restrictTotalDegree σ K d // ∀ i, eval (x i) p = y i} : ENNReal) /
          Fintype.card (restrictTotalDegree σ K d) =
        1 / ((Fintype.card K : ENNReal) ^ Fintype.card ι) := by
    apply (ENNReal.div_eq_div_iff hq (by simp) hp (by simp)).2
    norm_cast
    simpa [mul_comm] using hcount
  simpa [Fintype.card_subtype] using heq

end Erdos571.Interpolation12
