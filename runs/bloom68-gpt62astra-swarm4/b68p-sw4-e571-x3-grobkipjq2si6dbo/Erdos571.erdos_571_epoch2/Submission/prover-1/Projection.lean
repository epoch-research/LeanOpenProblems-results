import FormalConjecturesUtil

/-! # Separating projections and Vandermonde interpolation charts -/

namespace Erdos571

open Polynomial
open scoped BigOperators

/-- Some parameter in any set of more than `N * (E * E)` candidates separates
all `E` distinct rows by the linear form with weights `1, h, h², …`. -/
theorem exists_injective_projection_in_finset {K : Type*} [Field K] {E N : ℕ}
    (t : Fin E → Fin N → K) (ht : Function.Injective t)
    (S : Finset K) (hS : N * (E * E) < S.card) :
    ∃ h ∈ S, Function.Injective (fun e => ∑ k : Fin N, h ^ k.val * t e k) := by
  classical
  let D (ij : Fin E × Fin E) := ofFn N (t ij.1 - t ij.2)
  -- Diagonal pairs contribute nothing: `Polynomial.roots 0` is empty.
  let bad (ij : Fin E × Fin E) := (D ij).roots.toFinset
  have hbad (ij : Fin E × Fin E) : (bad ij).card ≤ N := calc
    _ ≤ (D ij).roots.card := (D ij).roots.toFinset_card_le
    _ ≤ (D ij).natDegree := (D ij).card_roots'
    _ ≤ N := natDegree_le_of_degree_le (ofFn_degree_lt (t ij.1 - t ij.2)).le
  have hcount : (Finset.univ.biUnion bad).card ≤ N * (E * E) := by
    simpa [Nat.mul_comm] using
      Finset.card_biUnion_le_card_mul Finset.univ bad N (fun ij _ => hbad ij)
  obtain ⟨h, hhS, hh⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcount.trans_lt hS)
  refine ⟨h, hhS, ?_⟩
  intro i j heq
  by_contra hij
  apply hh
  refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Multiset.mem_toFinset.mpr ?_⟩
  apply mem_roots'.mpr
  constructor
  · change ofFn N (t i - t j) ≠ 0
    rw [map_sub, sub_ne_zero]
    exact (injective_ofFn N).ne (ht.ne hij)
  · change (ofFn N (t i - t j)).eval h = 0
    rw [map_sub, eval_sub, sub_eq_zero]
    simpa only [ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial, mul_comm] using heq

section FiniteBase

variable (k₀ : Type*) [Field k₀] [Fintype k₀] {K : Type*} [Field K] [Algebra k₀ K]
    {E N : ℕ} (t : Fin E → Fin N → K) (ht : Function.Injective t)
    (hcard : N * (E * E) < Fintype.card k₀)

include ht hcard

/-- The separating parameter can be chosen in the finite base field, even when
`K` is an infinite extension. -/
theorem exists_injective_projection :
    ∃ h : k₀, Function.Injective
      (fun e => ∑ k : Fin N, (algebraMap k₀ K h) ^ k.val * t e k) := by
  classical
  let S := Finset.univ.image (algebraMap k₀ K)
  have hS : N * (E * E) < S.card := by
    simpa only [S, Finset.card_image_of_injective _ (algebraMap k₀ K).injective,
      Finset.card_univ] using hcard
  obtain ⟨z, hz, hinj⟩ := exists_injective_projection_in_finset t ht S hS
  obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨h, hinj⟩

/-- At a separating parameter the Vandermonde matrix on the projected rows is nonsingular. -/
theorem exists_projection_det_vandermonde_ne_zero :
    ∃ h : k₀, (Matrix.vandermonde
      (fun e => ∑ k : Fin N, (algebraMap k₀ K h) ^ k.val * t e k)).det ≠ 0 := by
  obtain ⟨h, hh⟩ := exists_injective_projection k₀ t ht hcard
  exact ⟨h, Matrix.det_vandermonde_ne_zero_iff.mpr hh⟩

/-- One chart works for all right-hand sides: on the projected rows, any prescribed
values have a unique interpolant with `E` coefficients. -/
theorem exists_projection_interpolation_chart :
    ∃ h : k₀, ∀ y : Fin E → K, ∃! c : Fin E → K, ∀ e,
      ∑ j : Fin E, (∑ k : Fin N, (algebraMap k₀ K h) ^ k.val * t e k) ^ j.val * c j = y e := by
  obtain ⟨h, hh⟩ := exists_projection_det_vandermonde_ne_zero k₀ t ht hcard
  let A := Matrix.vandermonde (fun e => ∑ k : Fin N, (algebraMap k₀ K h) ^ k.val * t e k)
  have hA : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hh)
  have hb : Function.Bijective A.mulVec :=
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hA, Matrix.mulVec_surjective_iff_isUnit.mpr hA⟩
  refine ⟨h, fun y => ?_⟩
  simpa only [funext_iff, A, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using
    hb.existsUnique y

end FiniteBase

/-- Prime-field version, with the size hypothesis expressed directly in terms of `p`. -/
theorem exists_injective_projection_zmod {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra (ZMod p) K] {E N : ℕ}
    (t : Fin E → Fin N → K) (ht : Function.Injective t) (hp : N * (E * E) < p) :
    ∃ h : ZMod p, Function.Injective
      (fun e => ∑ k : Fin N, (algebraMap (ZMod p) K h) ^ k.val * t e k) :=
  exists_injective_projection (ZMod p) t ht (by simpa only [ZMod.card] using hp)

end Erdos571
