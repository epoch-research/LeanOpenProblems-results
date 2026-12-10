import FormalConjecturesUtil

/-!
# The algebraic core of the Bose--Chowla construction

For a multiset `s` of parameters in a field `K`, `prodXAddC s` is the monic
polynomial `∏ a ∈ s, (X + C a)`. Its degree is `s.card`, and its roots, with
multiplicity, are the negatives of the parameters.

If `θ` has no nonzero polynomial relation of degree less than `h`, equality
of products of `h` factors `θ + algebraMap K L a` implies equality of the
parameter multisets. The difference of the two monic polynomials has degree
strictly less than `h`, so it vanishes as a polynomial. Taking roots then
recovers every parameter, including its multiplicity.

The main minimal-polynomial interface is `multiset_eq_of_prod_eq`: it assumes
`IsIntegral K θ` and `(minpoly K θ).natDegree = h`. A stronger version only
requires `h ≤ (minpoly K θ).natDegree`. The degree-three specializations are
`multiset_eq_of_prod_eq_three` and `triple_eq_of_prod_eq`.

This file is independent of `Submission.Spec` and its conjectures. It proves
only the algebraic uniqueness step, not the finite-field/discrete-logarithm
construction or an asymptotic assertion.
-/

namespace BoseChowla

open Polynomial

section PolynomialProducts

variable {R : Type*} [CommRing R]

/-- The monic polynomial whose linear factors are `X + C a`, counted with
all the multiplicities in the parameter multiset. -/
noncomputable def prodXAddC (s : Multiset R) : R[X] :=
  (s.map fun a => X + C a).prod

/-- Products of the factors `X + C a` are monic, even for the empty multiset. -/
theorem monic_prodXAddC (s : Multiset R) : (prodXAddC s).Monic :=
  monic_multiset_prod_of_monic s _ fun a _ => monic_X_add_C a

@[simp]
theorem natDegree_prodXAddC [Nontrivial R] (s : Multiset R) :
    (prodXAddC s).natDegree = s.card := by
  simpa [prodXAddC, Multiset.map_map] using
    natDegree_multiset_prod_X_sub_C_eq_card (s.map fun a => -a)

@[simp]
theorem degree_prodXAddC [Nontrivial R] (s : Multiset R) :
    (prodXAddC s).degree = (s.card : WithBot ℕ) := by
  rw [degree_eq_natDegree (monic_prodXAddC s).ne_zero, natDegree_prodXAddC]

/-- Negating the roots recovers the parameter multiset, not merely its support. -/
@[simp]
theorem roots_prodXAddC [IsDomain R] (s : Multiset R) :
    (prodXAddC s).roots = s.map (fun a => -a) := by
  simpa [prodXAddC, Multiset.map_map] using
    roots_multiset_prod_X_sub_C (s.map fun a => -a)

/-- The product polynomial determines all parameters, with multiplicity. -/
theorem prodXAddC_injective [IsDomain R] :
    Function.Injective (prodXAddC (R := R)) := by
  intro s t hst
  apply Multiset.map_injective (neg_injective (G := R))
  simpa only [roots_prodXAddC] using congrArg Polynomial.roots hst

/-- Evaluation of the product polynomial is the product used in Bose--Chowla. -/
@[simp]
theorem aeval_prodXAddC {A : Type*} [CommRing A] [Algebra R A]
    (θ : A) (s : Multiset R) :
    aeval θ (prodXAddC s) = (s.map fun a => θ + algebraMap R A a).prod := by
  simp [prodXAddC, map_multiset_prod, Multiset.map_map]

end PolynomialProducts

section AlgebraicCore

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {θ : L}

/-- Two monic polynomials of the same degree at most `h` are determined by
their values at `θ`, provided no nonzero polynomial of degree less than `h`
vanishes at `θ`. The strict degree bound applies to their difference. -/
theorem monic_eq_of_aeval_eq_of_no_relation {h : ℕ}
    (hθ : ∀ p : K[X], p.degree < (h : WithBot ℕ) → aeval θ p = 0 → p = 0)
    {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (hdegree : p.natDegree = q.natDegree) (hbound : p.natDegree ≤ h)
    (heval : aeval θ p = aeval θ q) : p = q := by
  apply eq_of_sub_eq_zero
  apply hθ (p - q)
  · have hdegree' : p.degree = q.degree := by
      rw [degree_eq_natDegree hp.ne_zero, degree_eq_natDegree hq.ne_zero, hdegree]
    have hlt := degree_sub_lt_left hdegree' hp.ne_zero
      (hp.leadingCoeff.trans hq.leadingCoeff.symm)
    apply hlt.trans_le
    rw [degree_eq_natDegree hp.ne_zero]
    exact WithBot.coe_le_coe.mpr hbound
  · rw [map_sub, heval, sub_self]

/-- An integral element has no nonzero relation below its minimal-polynomial
degree. A lower bound on that degree suffices. -/
theorem eq_zero_of_aeval_eq_zero_of_degree_lt {h : ℕ}
    (hθ : IsIntegral K θ) (hdegree : h ≤ (minpoly K θ).natDegree)
    {p : K[X]} (hp : p.degree < (h : WithBot ℕ)) (heval : aeval θ p = 0) :
    p = 0 := by
  apply eq_zero_of_dvd_of_degree_lt (minpoly.dvd K θ heval)
  apply hp.trans_le
  rw [degree_eq_natDegree (minpoly.ne_zero hθ)]
  exact WithBot.coe_le_coe.mpr hdegree

/-- A minimal-polynomial version of monic polynomial uniqueness under evaluation.
The individual polynomials may have degree equal to the minimal-polynomial degree. -/
theorem monic_eq_of_aeval_eq (hθ : IsIntegral K θ)
    {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (hdegree : p.natDegree = q.natDegree)
    (hbound : p.natDegree ≤ (minpoly K θ).natDegree)
    (heval : aeval θ p = aeval θ q) : p = q := by
  exact monic_eq_of_aeval_eq_of_no_relation
    (fun _ hp heval => eq_zero_of_aeval_eq_zero_of_degree_lt hθ le_rfl hp heval)
    hp hq hdegree hbound heval

/-- The multiset form of the algebraic Bose--Chowla argument under the direct
hypothesis that there is no nonzero relation of degree less than `h`.
There is no distinctness assumption on the parameters. -/
theorem multiset_eq_of_prod_eq_of_no_relation {h : ℕ}
    (hθ : ∀ p : K[X], p.degree < (h : WithBot ℕ) → aeval θ p = 0 → p = 0)
    {s t : Multiset K} (hs : s.card = h) (ht : t.card = h)
    (hprod : (s.map fun a => θ + algebraMap K L a).prod =
      (t.map fun a => θ + algebraMap K L a).prod) : s = t := by
  apply prodXAddC_injective
  apply monic_eq_of_aeval_eq_of_no_relation hθ (monic_prodXAddC s) (monic_prodXAddC t)
  · simp only [natDegree_prodXAddC, hs, ht]
  · simp only [natDegree_prodXAddC, hs, le_refl]
  · simpa only [aeval_prodXAddC] using hprod

/-- Products of `h` shifted parameters determine their multiset whenever `h`
is at most the minimal-polynomial degree of the integral element `θ`. -/
theorem multiset_eq_of_prod_eq_of_le {h : ℕ}
    (hθ : IsIntegral K θ) (hdegree : h ≤ (minpoly K θ).natDegree)
    {s t : Multiset K} (hs : s.card = h) (ht : t.card = h)
    (hprod : (s.map fun a => θ + algebraMap K L a).prod =
      (t.map fun a => θ + algebraMap K L a).prod) : s = t := by
  exact multiset_eq_of_prod_eq_of_no_relation
    (fun _ hp heval => eq_zero_of_aeval_eq_zero_of_degree_lt hθ hdegree hp heval)
    hs ht hprod

/-- The usual Bose--Chowla algebraic core: equal products of `h` shifted
parameters in an extension of degree `h` give equal parameter multisets.
Repeated parameters are allowed. Only the degree of `θ` is needed, not the
degree of the ambient extension. -/
theorem multiset_eq_of_prod_eq {h : ℕ}
    (hθ : IsIntegral K θ) (hdegree : (minpoly K θ).natDegree = h)
    {s t : Multiset K} (hs : s.card = h) (ht : t.card = h)
    (hprod : (s.map fun a => θ + algebraMap K L a).prod =
      (t.map fun a => θ + algebraMap K L a).prod) : s = t := by
  exact multiset_eq_of_prod_eq_of_le hθ hdegree.ge hs ht hprod

/-- Degree-three multiset uniqueness, in the form needed to turn equality of
three discrete-logarithm sums into equality of parameter multisets. -/
theorem multiset_eq_of_prod_eq_three
    (hθ : IsIntegral K θ) (hdegree : (minpoly K θ).natDegree = 3)
    {s t : Multiset K} (hs : s.card = 3) (ht : t.card = 3)
    (hprod : (s.map fun a => θ + algebraMap K L a).prod =
      (t.map fun a => θ + algebraMap K L a).prod) : s = t :=
  multiset_eq_of_prod_eq hθ hdegree hs ht hprod

/-- An explicit six-parameter version of degree-three uniqueness. The result
is an equality of multisets, so it covers repeated parameters as well. -/
theorem triple_eq_of_prod_eq
    (hθ : IsIntegral K θ) (hdegree : (minpoly K θ).natDegree = 3)
    {a₁ a₂ a₃ b₁ b₂ b₃ : K}
    (hprod : (θ + algebraMap K L a₁) * (θ + algebraMap K L a₂) *
        (θ + algebraMap K L a₃) =
      (θ + algebraMap K L b₁) * (θ + algebraMap K L b₂) *
        (θ + algebraMap K L b₃)) :
    ({a₁, a₂, a₃} : Multiset K) = {b₁, b₂, b₃} := by
  apply multiset_eq_of_prod_eq_three hθ hdegree (by simp) (by simp)
  simpa [mul_assoc] using hprod

/-- If `θ` has degree greater than one, every shifted parameter is nonzero,
as required when taking discrete logarithms in a finite field. -/
theorem add_algebraMap_ne_zero
    (hθ : IsIntegral K θ) (hdegree : 1 < (minpoly K θ).natDegree) (a : K) :
    θ + algebraMap K L a ≠ 0 := by
  intro hzero
  have hpoly : (X + C a : K[X]) = 0 :=
    eq_zero_of_aeval_eq_zero_of_degree_lt hθ (le_refl _)
      (by simpa using (WithBot.coe_lt_coe.mpr hdegree)) (by simpa using hzero)
  exact (monic_X_add_C a).ne_zero hpoly

end AlgebraicCore

end BoseChowla
