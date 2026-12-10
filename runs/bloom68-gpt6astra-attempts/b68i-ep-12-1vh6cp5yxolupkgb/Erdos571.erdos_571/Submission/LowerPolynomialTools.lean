import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

/-!
Elementary polynomial ingredients for the Lang--Weil-free lower-bound investigation.

This file does NOT assert the compactness escape-polynomial lemma or the Turán lower bound.
It has no dependency on `Submission.Spec`, and contains no additional axioms or proof holes.
-/

namespace TuranLower

open MvPolynomial
open scoped BigOperators

variable {K σ ι : Type*} [Field K]

/-- Two distinct affine points can be separated by a degree-at-most-one polynomial. -/
theorem exists_affine_separator {x y : σ → K} (hxy : x ≠ y) :
    ∃ f : MvPolynomial σ K,
      f.totalDegree ≤ 1 ∧ eval x f = 1 ∧ eval y f = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  let f : MvPolynomial σ K := C ((x i - y i)⁻¹) * (X i - C (y i))
  refine ⟨f, ?_, ?_, ?_⟩
  · calc
      f.totalDegree ≤ (C ((x i - y i)⁻¹) : MvPolynomial σ K).totalDegree +
          (X i - C (y i) : MvPolynomial σ K).totalDegree := totalDegree_mul _ _
      _ ≤ 1 := by
        have hd := totalDegree_sub (X i : MvPolynomial σ K) (C (y i))
        simpa using hd
  · simp [f, sub_ne_zero.mpr hi]
  · simp [f]

/-- Multivariate Lagrange interpolation; no lower bound on the field size is required. -/
theorem exists_interpolation_polynomial [Fintype ι]
    (x : ι → σ → K) (hx : Function.Injective x) (values : ι → K) :
    ∃ f : MvPolynomial σ K,
      f.totalDegree ≤ Fintype.card ι - 1 ∧ ∀ i, eval (x i) f = values i := by
  classical
  have hsep : ∀ i : ι, ∀ j : {j : ι // j ≠ i},
      ∃ f : MvPolynomial σ K,
        f.totalDegree ≤ 1 ∧ eval (x i) f = 1 ∧ eval (x j) f = 0 := by
    intro i j
    exact exists_affine_separator (fun h => j.property (hx h).symm)
  choose sep hd hleft hright using hsep
  let L : ι → MvPolynomial σ K := fun i => ∏ j : {j : ι // j ≠ i}, sep i j
  have hLdeg (i : ι) : (L i).totalDegree ≤ Fintype.card ι - 1 := by
    calc
      (L i).totalDegree ≤ ∑ j : {j : ι // j ≠ i}, (sep i j).totalDegree :=
        totalDegree_finsetProd _ _
      _ ≤ ∑ _j : {j : ι // j ≠ i}, 1 := Finset.sum_le_sum fun j _ => hd i j
      _ = Fintype.card ι - 1 := by simp
  have hLself (i : ι) : eval (x i) (L i) = 1 := by
    simp [L, hleft]
  have hLother (i j : ι) (hij : j ≠ i) : eval (x j) (L i) = 0 := by
    simp only [L, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨j, hij⟩ : {j : ι // j ≠ i}))
      (hright i ⟨j, hij⟩)
  refine ⟨∑ i, C (values i) * L i, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simpa using hLdeg i)
  · intro j
    rw [map_sum, Finset.sum_eq_single j]
    · simp [hLself]
    · intro i _ hij
      simp [hLother i j (Ne.symm hij)]
    · simp

/-- The finite-degree evaluation linear map onto any finite set of distinct points. -/
noncomputable def boundedEvaluation [Fintype ι] (D : ℕ) (x : ι → σ → K) :
    restrictTotalDegree σ K D →ₗ[K] (ι → K) :=
  LinearMap.pi fun i =>
    (aeval (x i) : MvPolynomial σ K →ₐ[K] K).toLinearMap.comp (Submodule.subtype _)

/-- Interpolation gives full row rank of the evaluation matrix, in surjectivity form. -/
theorem boundedEvaluation_surjective [Fintype ι] (D : ℕ) (x : ι → σ → K)
    (hx : Function.Injective x) (hD : Fintype.card ι - 1 ≤ D) :
    Function.Surjective (boundedEvaluation D x) := by
  intro values
  obtain ⟨f, hf, hv⟩ := exists_interpolation_polynomial x hx values
  refine ⟨⟨f, (mem_restrictTotalDegree σ D f).mpr (hf.trans hD)⟩, ?_⟩
  funext i
  exact hv i

/-- A nonzero multivariate polynomial cannot vanish on a box with infinite sides. -/
theorem exists_eval_ne_zero_on_infinite_box (s : σ → Set K)
    (hs : ∀ i, (s i).Infinite) {f : MvPolynomial σ K} (hf : f ≠ 0) :
    ∃ x : σ → K, (∀ i, x i ∈ s i) ∧ eval x f ≠ 0 := by
  classical
  by_contra! h
  apply hf
  apply MvPolynomial.funext_set s hs
  intro x hx
  simpa using h x (fun i => hx i (Set.mem_univ i))

/-- Simultaneously avoid any finite list of nonzero polynomials on an infinite box.
This is the finite-satisfiability step used to create independent fiber coordinates. -/
theorem exists_avoid_finite_polynomials (s : σ → Set K)
    (hs : ∀ i, (s i).Infinite) (polys : Finset (MvPolynomial σ K))
    (hpolys : ∀ f ∈ polys, f ≠ 0) :
    ∃ x : σ → K, (∀ i, x i ∈ s i) ∧ ∀ f ∈ polys, eval x f ≠ 0 := by
  classical
  have hp : (∏ f ∈ polys, f) ≠ 0 := Finset.prod_ne_zero_iff.mpr hpolys
  obtain ⟨x, hx, hval⟩ := exists_eval_ne_zero_on_infinite_box s hs hp
  refine ⟨x, hx, ?_⟩
  simpa only [map_prod, Finset.prod_ne_zero_iff] using hval

section FiberCounting

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W]

/-- A surjective linear map has equally sized fibers, in an explicit product form. -/
noncomputable def linearMapFiberProduct (f : V →ₗ[K] W)
    (hf : Function.Surjective f) (w₀ : W) :
    V ≃ W × {v : V // f v = w₀} := by
  classical
  let sec : W → V := fun w => (hf w).choose
  have hsection (w : W) : f (sec w) = w := (hf w).choose_spec
  exact
    { toFun := fun v => (f v, ⟨v - sec (f v) + sec w₀, by simp [hsection]⟩)
      invFun := fun z => z.2.1 - sec w₀ + sec z.1
      left_inv := fun v => by dsimp; abel
      right_inv := fun z => by
        rcases z with ⟨w, v, hv⟩
        apply Prod.ext
        · simp [hv, hsection]
        · apply Subtype.ext
          dsimp
          simp only [map_add, map_sub, hv, hsection, sub_self, zero_add]
          abel }

/-- Exact finite-counting identity underlying uniform independent evaluations. -/
theorem surjective_linear_fiber_count (f : V →ₗ[K] W)
    (hf : Function.Surjective f) (w₀ : W) :
    Nat.card V = Nat.card W * Nat.card {v : V // f v = w₀} := by
  rw [Nat.card_congr (linearMapFiberProduct f hf w₀), Nat.card_prod]

end FiberCounting

/-- Every target evaluation vector has exactly a `|K|^|ι|`-th of the polynomials.
The multiplication form avoids division and probability-measure conventions. -/
theorem boundedEvaluation_fiber_count [Fintype K] [Fintype ι] [Finite σ]
    (D : ℕ) (x : ι → σ → K) (hx : Function.Injective x)
    (hD : Fintype.card ι - 1 ≤ D) (values : ι → K) :
    Nat.card (restrictTotalDegree σ K D) =
      Fintype.card K ^ Fintype.card ι *
        Nat.card {f : restrictTotalDegree σ K D // boundedEvaluation D x f = values} := by
  classical
  simpa [Nat.card_eq_fintype_card] using
    surjective_linear_fiber_count (boundedEvaluation D x)
      (boundedEvaluation_surjective D x hx hD) values

/-- A finite second-moment sieve. If the complement of an exceptional coefficient set
is too large to consist solely of low-edge-count outcomes, a dense good outcome exists.
The assumptions are finite-sum inequalities, with no probability-space convention. -/
theorem exists_good_large_of_second_moment {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bad : Finset Ω) (X : Ω → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hmoment : ∑ ω, (X ω - μ) ^ 2 ≤ μ * Fintype.card Ω)
    (hsize : 4 * (Fintype.card Ω : ℝ) < μ * (Fintype.card {ω // ω ∉ bad} : ℝ)) :
    ∃ ω, ω ∉ bad ∧ μ / 2 ≤ X ω := by
  classical
  by_contra! h
  have hsq (ω : Ω) (hω : ω ∉ bad) : μ ^ 2 ≤ 4 * (X ω - μ) ^ 2 := by
    have hX := h ω hω
    have hbound : μ / 2 ≤ μ - X ω := by linarith
    have hmul := mul_self_le_mul_self (le_of_lt (half_pos hμ)) hbound
    nlinarith
  have hsum : (Fintype.card {ω // ω ∉ bad} : ℝ) * μ ^ 2 ≤
      4 * ∑ ω, (X ω - μ) ^ 2 := by
    calc
      (Fintype.card {ω // ω ∉ bad} : ℝ) * μ ^ 2 =
          ∑ ω ∈ Finset.univ.filter (fun ω => ω ∉ bad), μ ^ 2 := by
        simp [Fintype.card_subtype]
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ω ∉ bad), 4 * (X ω - μ) ^ 2 :=
        Finset.sum_le_sum fun ω hω => hsq ω (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω, 4 * (X ω - μ) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro ω _ _
        positivity
      _ = 4 * ∑ ω, (X ω - μ) ^ 2 := by rw [Finset.mul_sum]
  have hfinal := mul_lt_mul_of_pos_left hsize hμ
  have hmoment' := mul_le_mul_of_nonneg_left hmoment (show (0 : ℝ) ≤ 4 by norm_num)
  nlinarith



end TuranLower
