import FormalConjecturesUtil

/-!
# Bose–Chowla algebra

Unconditional multiset version: equal products of linear factors at an element
whose minimal polynomial has sufficiently large degree have equal factor
multisets. Repetitions are explicitly included. No problem conjecture is used.
-/

open Polynomial
open scoped Polynomial

namespace BoseAlgebra

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- A product of monic linear polynomials evaluated at an extension element. -/
lemma aeval_linear_product (θ : K) (s : Multiset F) :
    aeval θ (s.map (fun a => X - C a)).prod =
      (s.map (fun a => θ - algebraMap F K a)).prod := by
  simp only [map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub,
    aeval_X, aeval_C]

/-- Equal products of `r` factors at `θ` have equal factor multisets provided
`θ` has minimal polynomial of degree at least `r`. The top-degree terms cancel,
so equality of evaluations implies equality of polynomials, and polynomial
roots recover the factor multiset. -/
theorem linear_product_injective (θ : K) {r : ℕ} (hr : 0 < r)
    (hdeg : r ≤ (minpoly F θ).natDegree)
    (s t : Multiset F) (hs : s.card = r) (ht : t.card = r)
    (heq : (s.map (fun a => θ - algebraMap F K a)).prod =
      (t.map (fun a => θ - algebraMap F K a)).prod) : s = t := by
  let p : F[X] := (s.map (fun a => X - C a)).prod
  let q : F[X] := (t.map (fun a => X - C a)).prod
  have hp : p.IsMonicOfDegree r :=
    ⟨by simpa [p, hs] using natDegree_multiset_prod_X_sub_C_eq_card s,
      monic_multisetProd_X_sub_C s⟩
  have hq : q.IsMonicOfDegree r :=
    ⟨by simpa [q, ht] using natDegree_multiset_prod_X_sub_C_eq_card t,
      monic_multisetProd_X_sub_C t⟩
  have hlt : (p - q).natDegree < r := hp.natDegree_sub_lt hr.ne' hq
  have heval : aeval θ (p - q) = 0 := by
    simp only [map_sub, p, q, aeval_linear_product, heq, sub_self]
  have hpq : p = q := by
    apply sub_eq_zero.mp
    by_contra hn
    have hmin := minpoly.degree_le_of_ne_zero F θ hn heval
    have hnat := natDegree_le_natDegree hmin
    omega
  have hroots := congrArg Polynomial.roots hpq
  simpa only [p, q, roots_multiset_prod_X_sub_C] using hroots

/-- A multiplicative generator of a finite extension generates the extension as
a field and hence has minimal-polynomial degree equal to the extension degree. -/
theorem generator_minpoly_degree [Finite K] (g : Kˣ)
    (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) :
    (minpoly F (g : K)).natDegree = Module.finrank F K := by
  haveI : FiniteDimensional F K := Module.Finite.of_finite
  apply (Field.primitive_element_iff_minpoly_natDegree_eq F (g : K)).mp
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · rw [hx]
    exact (IntermediateField.adjoin F {(g : K)}).zero_mem
  · obtain ⟨n, hn⟩ := Set.mem_range.mp (hg (Units.mk0 x hx))
    rw [show x = (g : K) ^ n by norm_cast; rw [hn, Units.val_mk0]]
    exact zpow_mem (IntermediateField.mem_adjoin_simple_self F (E := K) (g : K)) n

#print axioms aeval_linear_product
#print axioms linear_product_injective
#print axioms generator_minpoly_degree

end BoseAlgebra
