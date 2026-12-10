import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Separating a finite list of points by polynomial evaluation

For an injective list of `m` points of `Kⁿ`, all but at most `m² * n` parameters `z : K`
separate the list by `x ↦ ∑ j, x j * z ^ j.val`. Consequently `z` can be chosen in the
image of any prescribed set of more than `m² * n` elements of the base field.
-/

namespace Erdos571

/-- Evaluation of the polynomial whose coefficients are the coordinates of `u`. -/
def separatorEval {K : Type*} [Semiring K] {n : ℕ} (z : K) (u : Fin n → K) : K :=
  ∑ j : Fin n, u j * z ^ j.val

variable {K : Type*} [Field K] {m n : ℕ}

/-- The entire exceptional set has cardinality at most the number of ordered pairs of
points times the coordinate dimension. This does not require `K` to be finite. -/
theorem exists_exceptionalSeparatorFinset {ι : Type*} [Fintype ι] {x : ι → Fin n → K}
    (hx : Function.Injective x) :
    ∃ bad : Finset K, bad.card ≤ (Fintype.card ι) ^ 2 * n ∧
      ∀ z, z ∈ bad ↔ ¬ Function.Injective (fun i ↦ separatorEval z (x i)) := by
  classical
  let p (i : ι) := Polynomial.ofFn n (x i)
  have hp : Function.Injective p := (Polynomial.injective_ofFn n).comp hx
  have hdeg (i : ι) : (p i).natDegree ≤ n :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.ofFn_degree_lt (x i)).le
  have heval (i : ι) (z : K) : (p i).eval z = separatorEval z (x i) := by
    simp only [p, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial, separatorEval]
  let roots (r : ι × ι) := (p r.1 - p r.2).roots.toFinset
  refine ⟨Finset.univ.biUnion roots, ?_, fun z ↦ ?_⟩
  · calc
      _ ≤ (Finset.univ : Finset (ι × ι)).card * n := by
        apply Finset.card_biUnion_le_card_mul
        intro r _
        exact ((p r.1 - p r.2).roots.toFinset_card_le.trans (Polynomial.card_roots' _)).trans
          ((Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg _) (hdeg _)))
      _ = _ := by simp [pow_two]
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, roots, Multiset.mem_toFinset,
      Polynomial.mem_roots', Polynomial.IsRoot.def, Polynomial.eval_sub, ne_eq, sub_eq_zero,
      heval, hp.eq_iff, Function.not_injective_iff, Prod.exists, and_comm]

/-- An injectively parameterized set of candidate values of sufficient size contains a
separator. Neither the candidate type nor the extension field need be finite. -/
theorem exists_separatingParameter_mem_embedding {α ι : Type*} [Fintype ι] {x : ι → Fin n → K}
    (hx : Function.Injective x) (e : α ↪ K) (S : Finset α)
    (hS : (Fintype.card ι) ^ 2 * n < S.card) :
    ∃ t ∈ S, Function.Injective (fun i ↦ separatorEval (e t) (x i)) := by
  classical
  obtain ⟨bad, hbad, hmem⟩ := exists_exceptionalSeparatorFinset hx
  have h : bad.card < (S.map e).card := by simpa only [Finset.card_map] using hbad.trans_lt hS
  obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hz
  exact ⟨t, ht, not_not.mp (fun hn ↦ hz' ((hmem _).mpr hn))⟩

/-- A separating parameter can be chosen in a fixed sufficiently large set of base elements. -/
theorem exists_separatingParameter_mem {F : Type*} [Field F] [Algebra F K]
    {x : Fin m → Fin n → K} (hx : Function.Injective x) (S : Finset F)
    (hS : m ^ 2 * n < S.card) :
    ∃ t ∈ S, Function.Injective (fun i ↦ separatorEval (algebraMap F K t) (x i)) :=
  exists_separatingParameter_mem_embedding hx ⟨algebraMap F K, (algebraMap F K).injective⟩ S
    (by simpa only [Fintype.card_fin] using hS)

/-- A sufficiently large finite base field contains a separating parameter. No positivity
assumptions on `m` or `n` are necessary. -/
theorem exists_separatingParameter (F : Type*) [Field F] [Finite F] [Algebra F K]
    {x : Fin m → Fin n → K} (hx : Function.Injective x) (hF : m ^ 2 * n < Nat.card F) :
    ∃ t : F, Function.Injective (fun i ↦ separatorEval (algebraMap F K t) (x i)) := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨t, _, ht⟩ := exists_separatingParameter_mem hx (Finset.univ : Finset F)
    (by simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using hF)
  exact ⟨t, ht⟩

/-- Over a field, pairwise distinct `y i` give an invertible matrix with entries `y i ^ k.val`. -/
theorem isUnit_vandermonde_of_injective {y : Fin m → K} (hy : Function.Injective y) :
    IsUnit (Matrix.vandermonde y) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hy).isUnit

/-- Recover all coefficients using just one inverse determinant. The `k`-th Cramer numerator
is `(V.updateCol k b).det` by `Matrix.cramer_apply`, so it is polynomial in the entries of
`V` and `b`. -/
theorem vandermonde_coeffs_eq_inv_det_smul_cramer {y a b : Fin m → K}
    (hy : Function.Injective y) (h : (Matrix.vandermonde y).mulVec a = b) :
    a = (Matrix.vandermonde y).det⁻¹ • (Matrix.vandermonde y).cramer b := by
  rw [← h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
    inv_mul_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr hy), one_smul]

end Erdos571
