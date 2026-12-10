import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Radical.Basic
noncomputable section
namespace WallFactors
open Polynomial
open scoped Polynomial.Bivariate
section Conversion
variable {R : Type*} [CommSemiring R]
abbrev toIterated : MvPolynomial (Fin 2) R ≃ₐ[R] R[X][Y] :=
  (Bivariate.equivMvPolynomial R).symm
theorem eval_toIterated (p : MvPolynomial (Fin 2) R) (x y : R) :
    ((toIterated p).map (evalRingHom x)).eval y = MvPolynomial.eval ![x, y] p := by
  rw [map_evalRingHom_eval]
  induction p using MvPolynomial.induction_on with
  | C a => simp [toIterated]
  | add p q hp hq => simp only [map_add, evalEval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, evalEval_mul, map_mul, hp]
    fin_cases i <;> simp [toIterated, evalEval_C]
theorem toIterated_monomial (d : Fin 2 →₀ ℕ) (r : R) :
    toIterated (MvPolynomial.monomial d r) = monomial (d 1) (monomial (d 0) r) := by
  simp only [MvPolynomial.monomial_eq, Finsupp.prod_pow, Fin.prod_univ_two, map_mul, map_pow,
    toIterated, Bivariate.equivMvPolynomial_symm_C, Bivariate.equivMvPolynomial_symm_X_0,
    Bivariate.equivMvPolynomial_symm_X_1]
  rw [← mul_assoc, ← C_pow, ← C_mul, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]
theorem coeff_toIterated (p : MvPolynomial (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    ((toIterated p).coeff (d 1)).coeff (d 0) = MvPolynomial.coeff d p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, MvPolynomial.coeff_add, hp, hq]
  | monomial m r =>
    have he : m = d ↔ m 0 = d 0 ∧ m 1 = d 1 := by rw [Finsupp.ext_iff, Fin.forall_fin_two]
    by_cases h : m 1 = d 1 <;>
      simp [toIterated_monomial, coeff_monomial, MvPolynomial.coeff_monomial, he, h]
theorem add_le_totalDegree_of_coeff_ne_zero (p : MvPolynomial (Fin 2) R) {i j : ℕ}
    (h : ((toIterated p).coeff i).coeff j ≠ 0) : j + i ≤ p.totalDegree := by
  rw [← finTwoArrowEquiv'_sum_eq (d := (j, i))]
  apply MvPolynomial.le_totalDegree
  rw [MvPolynomial.mem_support_iff, ← coeff_toIterated]
  exact h
theorem natDegree_coeff_toIterated_add_le (p : MvPolynomial (Fin 2) R) (i : ℕ)
    (h : (toIterated p).coeff i ≠ 0) : ((toIterated p).coeff i).natDegree + i ≤ p.totalDegree :=
  add_le_totalDegree_of_coeff_ne_zero p
    (by simpa only [coeff_natDegree, ne_eq, leadingCoeff_eq_zero] using h)
theorem natDegree_toIterated_le (p : MvPolynomial (Fin 2) R) :
    (toIterated p).natDegree ≤ p.totalDegree := by
  by_cases h : toIterated p = 0
  · simp [h]
  · have hb := natDegree_coeff_toIterated_add_le p (toIterated p).natDegree
      (by simpa only [coeff_natDegree, ne_eq, leadingCoeff_eq_zero] using h)
    exact (Nat.le_add_left ..).trans hb
theorem natDegree_coeff_toIterated_le (p : MvPolynomial (Fin 2) R) (i : ℕ) :
    ((toIterated p).coeff i).natDegree ≤ p.totalDegree := by
  by_cases h : (toIterated p).coeff i = 0
  · simp [h]
  · exact (Nat.le_add_right ..).trans (natDegree_coeff_toIterated_add_le p i h)
end Conversion
section Factors
open UniqueFactorizationMonoid
attribute [local instance low] Classical.propDecidable
variable {K : Type*} [Field K]
def components (p : MvPolynomial (Fin 2) K) : Finset K[X][Y] := primeFactors (toIterated p)
private lemma positive_degree {p : MvPolynomial (Fin 2) K} (hp : Irreducible p) :
    0 < p.totalDegree := by
  refine Nat.pos_of_ne_zero fun h => ?_
  obtain ⟨r, rfl⟩ : ∃ r, p = MvPolynomial.C r := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h⟩
  have hr : r ≠ 0 := fun hr => hp.ne_zero (by rw [hr, map_zero])
  exact hp.not_isUnit ((isUnit_iff_ne_zero.mpr hr).map MvPolynomial.C)
private lemma card_normalizedFactors_le (p : MvPolynomial (Fin 2) K) :
    (normalizedFactors (toIterated p)).card ≤ p.totalDegree := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu => simp [normalizedFactors_of_isUnit (hu.map toIterated)]
  | mul a i ha hi ih =>
    have hi' := hi.map toIterated
    rw [map_mul, normalizedFactors_mul hi'.ne_zero (EmbeddingLike.map_ne_zero_iff.mpr ha),
      normalizedFactors_irreducible hi', Multiset.card_add, Multiset.card_singleton,
      MvPolynomial.totalDegree_mul_of_isDomain hi.ne_zero ha]
    exact add_le_add (positive_degree hi) ih
theorem card_components_le (p : MvPolynomial (Fin 2) K) : (components p).card ≤ p.totalDegree := by
  simpa only [components, toFinset_normalizedFactors] using
    (Multiset.toFinset_card_le (normalizedFactors (toIterated p))).trans
      (card_normalizedFactors_le p)
theorem component_spec {p : MvPolynomial (Fin 2) K} (hp : p ≠ 0) {q : K[X][Y]}
    (hq : q ∈ components p) : Irreducible q ∧ q ∣ toIterated p ∧ q.natDegree ≤ p.totalDegree ∧
      ∀ i, (q.coeff i).natDegree ≤ p.totalDegree := by
  have hm := mem_primeFactors.mp hq
  have hd := dvd_of_mem_normalizedFactors hm
  have hd' : toIterated.symm q ∣ p := by
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd toIterated.symm hd
  have ht := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hd' hp
  refine ⟨irreducible_of_normalized_factor q hm, hd, ?_, fun i => ?_⟩
  · simpa only [AlgEquiv.apply_symm_apply] using
      (natDegree_toIterated_le (toIterated.symm q)).trans ht
  · simpa only [AlgEquiv.apply_symm_apply] using
      (natDegree_coeff_toIterated_le (toIterated.symm q) i).trans ht
theorem eval_zero_iff (p : MvPolynomial (Fin 2) K) (hp : p ≠ 0) (x y : K) :
    MvPolynomial.eval ![x, y] p = 0 ↔ ∃ q ∈ components p, (q.map (evalRingHom x)).eval y = 0 := by
  let F := (evalRingHom y).comp (mapRingHom (evalRingHom x))
  rw [← eval_toIterated]
  change F (toIterated p) = 0 ↔ ∃ q ∈ components p, F q = 0
  have hn : toIterated p ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hp
  simpa only [components, mem_primeFactors, map_multiset_prod, Multiset.prod_eq_zero_iff,
    Multiset.mem_map] using ((prod_normalizedFactors hn).map F).eq_zero_iff.symm
theorem exists_irreducible_cover (p : MvPolynomial (Fin 2) K) {D : ℕ} (hp : p ≠ 0)
    (hD : p.totalDegree ≤ D) : ∃ S : Finset K[X][Y], S.card ≤ D ∧
      (∀ q ∈ S, Irreducible q ∧ q.natDegree ≤ D ∧ ∀ i, (q.coeff i).natDegree ≤ D) ∧
      ∀ x y : K, MvPolynomial.eval ![x, y] p = 0 ↔ ∃ q ∈ S, (q.map (evalRingHom x)).eval y = 0 := by
  refine ⟨components p, (card_components_le p).trans hD, ?_, eval_zero_iff p hp⟩
  intro q hq
  obtain ⟨hi, _, hy, hx⟩ := component_spec hp hq
  exact ⟨hi, hy.trans hD, fun i => (hx i).trans hD⟩
end Factors
end WallFactors
