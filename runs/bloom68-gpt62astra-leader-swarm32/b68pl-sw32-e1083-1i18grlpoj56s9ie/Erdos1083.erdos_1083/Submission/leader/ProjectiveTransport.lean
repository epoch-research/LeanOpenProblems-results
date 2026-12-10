import FormalConjecturesUtil

/-! # Degree-preserving evaluation and clearing projective denominators

An affine degree-`D` test in projective coordinates `Y_j/Δ` can be evaluated after a
polynomial change `Y_j(X), Δ(X)` of degree at most `e`, at a total cost `eD`.
The ordinary linear recovery case is included. All statements hold over any field.
-/

namespace Erdos1083.ProjectiveTransport

open MvPolynomial
open scoped BigOperators

variable {σ τ K : Type*} [Field K]

noncomputable def clear (D : ℕ) (δ : MvPolynomial σ K) (g : τ → MvPolynomial σ K)
    (f : MvPolynomial τ K) : MvPolynomial σ K :=
  ∑ m ∈ f.support, C (coeff m f) * δ ^ (D - m.sum (fun _ e => e)) * ∏ j ∈ m.support, g j ^ m j

/-- Sharp degree bound for clearing the denominator in an affine polynomial test. -/
theorem totalDegree_clear (D e : ℕ) {δ : MvPolynomial σ K} {g : τ → MvPolynomial σ K}
    (hδ : δ.totalDegree ≤ e) (hg : ∀ i, (g i).totalDegree ≤ e)
    {f : MvPolynomial τ K} (hf : f.totalDegree ≤ D) : (clear D δ g f).totalDegree ≤ D * e := by
  apply totalDegree_finsetSum_le
  intro m hm
  let w := m.sum (fun _ a => a)
  have hw : w ≤ D := (le_totalDegree hm).trans hf
  have hprod : (∏ j ∈ m.support, g j ^ m j).totalDegree ≤ w * e := by
    refine (totalDegree_finsetProd _ _).trans ?_
    change _ ≤ (∑ j ∈ m.support, m j) * e
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg j)))
  have h1 : (C (coeff m f) * δ^(D-w)).totalDegree ≤ (D-w)*e := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hδ)
  refine (totalDegree_mul _ _).trans <| (Nat.add_le_add h1 hprod).trans ?_
  rw [← Nat.add_mul, Nat.sub_add_cancel hw]

/-- The cleared test recovers the `D`-homogenized value even if the numerators are
only given by their evaluations on the points being tested. -/
theorem eval_clear {D : ℕ} {δ : MvPolynomial σ K} {g : τ → MvPolynomial σ K}
    {f : MvPolynomial τ K} (hf : f.totalDegree ≤ D)
    {x : σ → K} {y : τ → K} {a : K} (hd : eval x δ = a)
    (hg : ∀ j, eval x (g j) = a * y j) :
    eval x (clear D δ g f) = a^D * eval y f := by
  rw [eval_eq y f, Finset.mul_sum]
  simp only [clear, map_sum, map_mul, map_pow, map_prod, eval_C, hg, hd, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hw : m.sum (fun _ e => e) ≤ D := (le_totalDegree hm).trans hf
  have h : a^(D - m.sum (fun _ e => e)) * a^(∑ j ∈ m.support, m j) = a^D := by
    rw [← pow_add]; congr 1; exact Nat.sub_add_cancel hw
  linear_combination MvPolynomial.coeff m f * (∏ j ∈ m.support, y j ^ m j) * h

/-- Ordinary linear substitution, given by a linear functional on a coordinate tuple. -/
noncomputable def linearForm [Fintype σ] [DecidableEq σ] (L : (σ → K) →ₗ[K] K) : MvPolynomial σ K :=
  ∑ j, C (L (Pi.single j 1)) * X j

@[simp] theorem eval_linearForm [Fintype σ] [DecidableEq σ] (L : (σ → K) →ₗ[K] K) (x : σ → K) :
    eval x (linearForm L) = L x := by
  classical
  simp only [linearForm, map_sum, map_mul, eval_C, eval_X]
  have hs : ∑ j : σ, x j • Pi.single j (1:K) = x := by ext j; simp [Pi.single_apply]
  conv_rhs => rw [← hs, map_sum]
  simp [mul_comm]

theorem totalDegree_linearForm [Fintype σ] [DecidableEq σ] (L : (σ → K) →ₗ[K] K) :
    (linearForm L).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _; exact (totalDegree_mul _ _).trans (by simp)

/-- Pullback at polynomial coordinates of common degree bound, without a denominator. -/
noncomputable def subst (g : τ → MvPolynomial σ K) (f : MvPolynomial τ K) : MvPolynomial σ K :=
  clear f.totalDegree 1 g f

@[simp] theorem eval_subst (g : τ → MvPolynomial σ K) (f : MvPolynomial τ K) (x : σ → K) :
    eval x (subst g f) = eval (fun i => eval x (g i)) f := by
  simpa [subst] using eval_clear (le_refl f.totalDegree) (δ := (1 : MvPolynomial σ K))
    (g := g) (x := x) (a := 1) (map_one _) (fun j => (one_mul (eval x (g j))).symm)

theorem totalDegree_subst {g : τ → MvPolynomial σ K} (f : MvPolynomial τ K) {e : ℕ}
    (hg : ∀ i, (g i).totalDegree ≤ e) : (subst g f).totalDegree ≤ f.totalDegree * e :=
  totalDegree_clear _ _ (by simp) hg (le_refl _)

/-- Scalar extension cannot increase the total degree of a test polynomial. -/
theorem totalDegree_map_le {L : Type*} [Field L] (h : K →+* L) (f : MvPolynomial σ K) :
    (map h f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [as_sum f, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [map_monomial]
  exact (totalDegree_monomial_le m _).trans (le_totalDegree hm)

end Erdos1083.ProjectiveTransport
