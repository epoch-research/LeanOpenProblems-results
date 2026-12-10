import FormalConjecturesUtil

/-!
# A uniform bound for nonsingular common zeros

For a square system of polynomials we construct a separator at each nonsingular zero using
only divided differences and a determinant. Counting linearly independent separators gives
a bound which does not depend on the field.
-/

namespace Erdos571

open MvPolynomial

variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K]

/-- Expand the difference from the value at `y` in the coordinate differences.
Disjoint-monomial induction keeps the total degrees under control in the addition step. -/
private theorem exists_difference_coeffs (y : V → K) (p : MvPolynomial V K) :
    ∃ A : V → MvPolynomial V K,
      (∑ j, A j * (X j - C (y j))) = p - C (eval y p) ∧
      ∀ j, (A j).totalDegree ≤ p.totalDegree := by
  classical
  induction p using MvPolynomial.induction_on'' with
  | C a => exact ⟨fun _ => 0, by simp, by simp⟩
  | monomial_add a b p ha hb hp hm =>
    obtain ⟨A, hA, dA⟩ := hm
    obtain ⟨B, hB, dB⟩ := hp
    have hd := disjoint_support_monomial (p := p) ha hb
    have hs : (monomial a b + p).support = (monomial a b).support ∪ p.support :=
      Finsupp.support_add_eq hd
    have hdeg : (monomial a b + p).totalDegree = max (monomial a b).totalDegree p.totalDegree := by
      simp only [totalDegree, hs, Finset.sup_union]
    refine ⟨fun j => A j + B j, ?_, fun j => ?_⟩
    · simp only [add_mul, Finset.sum_add_distrib, hA, hB, map_add]
      ring
    · rw [hdeg]
      exact (totalDegree_add _ _).trans (max_le_max (dA j) (dB j))
  | mul_X p k hp =>
    obtain ⟨A, hA, dA⟩ := hp
    have hdeg : p.totalDegree ≤ (p * X k).totalDegree := by
      by_cases h : p = 0
      · simp [h]
      · rw [totalDegree_mul_of_isDomain h (X_ne_zero k)]
        exact Nat.le_add_right _ _
    refine ⟨fun j => C (y k) * A j + if j = k then p else 0, ?_, fun j => ?_⟩
    · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hA,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_mul, eval_X]
      ring
    · apply le_trans _ hdeg
      apply (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by simpa using dA j)
      · split <;> simp

/-- Differentiating a divided-difference expansion at the base point isolates one coefficient. -/
private theorem eval_difference_coeff (y : V → K) {p : MvPolynomial V K}
    {A : V → MvPolynomial V K}
    (h : (∑ j, A j * (X j - C (y j))) = p - C (eval y p)) (k : V) :
    eval y (A k) = eval y (pderiv k p) := by
  classical
  have he := congrArg (fun q : MvPolynomial V K => eval y (pderiv k q)) h
  simpa [map_sum, pderiv_mul, pderiv_C, Pi.single_apply, apply_ite, mul_ite] using he

/-- In the determinant expansion each product contains one entry per column. -/
private theorem totalDegree_det_le (M : Matrix V V (MvPolynomial V K)) (D : ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card V * D := by
  classical
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [← map_intCast (C : K →+* MvPolynomial V K), totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun (j : V) _ => h (σ j) j)

/-- The determinant of the matrix of difference coefficients separates `y` from all other zeros. -/
private theorem exists_zero_separator (F : V → MvPolynomial V K) (D : ℕ)
    (hD : ∀ i, (F i).totalDegree ≤ D) (y : V → K) (hy : ∀ i, eval y (F i) = 0)
    (hJ : Matrix.det (fun i j => eval y (pderiv j (F i))) ≠ 0) :
    ∃ q : MvPolynomial V K, q.totalDegree ≤ Fintype.card V * D ∧ eval y q ≠ 0 ∧
      ∀ x : V → K, (∀ i, eval x (F i) = 0) → x ≠ y → eval x q = 0 := by
  classical
  choose A hA dA using fun i => exists_difference_coeffs y (F i)
  let M : Matrix V V (MvPolynomial V K) := Matrix.of A
  refine ⟨M.det, totalDegree_det_le M D (fun i j => (dA i j).trans (hD i)), ?_, ?_⟩
  · rw [(eval y).map_det]
    have hm : (eval y).mapMatrix M = fun i j => eval y (pderiv j (F i)) := by
      ext i j
      exact eval_difference_coeff y (hA i) j
    rwa [hm]
  · intro x hx hxy
    rw [(eval x).map_det]
    by_contra hn
    apply hxy
    apply sub_eq_zero.mp
    apply Matrix.eq_zero_of_mulVec_eq_zero hn
    funext i
    change (∑ j, eval x (A i j) * (x j - y j)) = 0
    simpa [map_sum, hx i, hy i] using congrArg (eval x) (hA i)

/-- The exponents indexing the bounded monomial basis inject into `V → Fin (1 + m)`. -/
private theorem finrank_restrictDegree_le (m : ℕ) :
    Module.finrank K (restrictDegree V K m) ≤ (1 + m) ^ Fintype.card V := by
  let E : Set (V →₀ ℕ) := {e | ∀ j, e j ≤ m}
  let pack : E → V → Fin (1 + m) := fun e j => ⟨e.val j, by have := e.prop j; omega⟩
  have hinj : Function.Injective pack := by
    intro a b h
    apply Subtype.ext
    ext j
    exact congrArg Fin.val (congrFun h j)
  calc
    Module.finrank K (restrictDegree V K m) = Nat.card E :=
      Module.finrank_eq_nat_card_basis (basisRestrictSupport K E)
    _ ≤ Nat.card (V → Fin (1 + m)) := Nat.card_le_card_of_injective pack hinj
    _ = _ := by simp [Nat.card_eq_fintype_card]

/-- Any set of nonsingular common zeros is finite, with a size bound independent of the field. -/
theorem finite_and_ncard_le_of_nonsingular_zeros (F : V → MvPolynomial V K) (D : ℕ)
    (hD : ∀ i, (F i).totalDegree ≤ D) (s : Set (V → K))
    (hs : ∀ z ∈ s, (∀ i, eval z (F i) = 0) ∧
      Matrix.det (fun i j => eval z (pderiv j (F i))) ≠ 0) :
    s.Finite ∧ s.ncard ≤ (1 + Fintype.card V * D) ^ Fintype.card V := by
  classical
  let m := Fintype.card V * D
  choose q hdeg hdiag hoff using fun y : s =>
    exists_zero_separator F D hD y (hs y y.prop).1 (hs y y.prop).2
  let Q : s → restrictDegree V K m := fun y => ⟨q y,
    restrictTotalDegree_le_restrictDegree V K m ((mem_restrictTotalDegree V m _).2 (hdeg y))⟩
  have hLI : LinearIndependent K Q := by
    refine linearIndependent_iff'.2 fun t a ha x hx => ?_
    have he : (∑ y ∈ t, a y * eval (x : V → K) (q y)) = 0 := by
      simpa only [Submodule.coe_sum, map_sum, Submodule.coe_smul, smul_eval, Submodule.coe_zero,
        map_zero, Q] using congrArg (fun f : restrictDegree V K m => eval (x : V → K) f.val) ha
    rw [Finset.sum_eq_single_of_mem x hx (fun y _ hy => by
      rw [hoff y x (hs x x.prop).1 (fun h => hy (Subtype.ext h.symm)), mul_zero])] at he
    exact (mul_eq_zero.mp he).resolve_right (hdiag x)
  let : Finite s := hLI.finite
  let := Fintype.ofFinite s
  refine ⟨s.toFinite, ?_⟩
  simpa only [Set.fintypeCard_eq_ncard] using
    hLI.fintype_card_le_finrank.trans (finrank_restrictDegree_le (V := V) (K := K) m)

/-- Uniform bound for the number of nonsingular common zeros of a square polynomial system. -/
theorem card_nonsingular_zeros_le (F : V → MvPolynomial V K) (D : ℕ)
    (hD : ∀ i, (F i).totalDegree ≤ D) :
    Nat.card {z : V → K // (∀ i, eval z (F i) = 0) ∧
      Matrix.det (fun i j => eval z (pderiv j (F i))) ≠ 0} ≤
        (1 + Fintype.card V * D) ^ Fintype.card V :=
  (finite_and_ncard_le_of_nonsingular_zeros F D hD
    {z : V → K | (∀ i, eval z (F i) = 0) ∧ Matrix.det (fun i j => eval z (pderiv j (F i))) ≠ 0}
    (fun _ hz => hz)).2

/-- The finite-field version stated using an explicit filter of all assignments. -/
theorem card_filter_nonsingular_zeros_le [Fintype K] (F : V → MvPolynomial V K) (D : ℕ)
    (hD : ∀ i, (F i).totalDegree ≤ D)
    [DecidablePred fun z : V → K => (∀ i, eval z (F i) = 0) ∧
      Matrix.det (fun i j => eval z (pderiv j (F i))) ≠ 0] :
    (Finset.univ.filter fun z : V → K => (∀ i, eval z (F i) = 0) ∧
      Matrix.det (fun i j => eval z (pderiv j (F i))) ≠ 0).card ≤
        (1 + Fintype.card V * D) ^ Fintype.card V := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using card_nonsingular_zeros_le F D hD

end Erdos571
