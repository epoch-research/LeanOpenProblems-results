import Mathlib

/-!
Finite-field point-counting once a finite projection has been supplied.
This is the elementary counting end of the proposed Noether-normalization route,
not an assumption that such a projection exists.
-/

open scoped BigOperators
open Finset

namespace Erdos571LowerAudit

variable {K I Y : Type*} [Field K] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]

/-- A fixed list of nonzero univariate equations bounds the number of coordinate tuples. -/
theorem card_coordinate_roots_le (P : I → Polynomial K) (hP : ∀ i, P i ≠ 0) :
    (Finset.univ.filter fun x : I → K => ∀ i, (P i).eval (x i) = 0).card ≤
      ∏ i, (P i).natDegree := by
  classical
  let R : I → Finset K := fun i => (P i).roots.toFinset
  have hsub : (Finset.univ.filter fun x : I → K => ∀ i, (P i).eval (x i) = 0) ⊆
      Fintype.piFinset R := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [Fintype.mem_piFinset, R, Multiset.mem_toFinset]
    exact fun i => (Polynomial.mem_roots (hP i)).mpr (hx i)
  calc
    _ ≤ (Fintype.piFinset R).card := Finset.card_le_card hsub
    _ = ∏ i, (R i).card := Fintype.card_piFinset _
    _ ≤ ∏ i, (P i).natDegree := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro i _
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (P i))

/-- If a polynomial-coordinate projection has uniformly finite fibers, its rational
points are bounded by the number of possible images times the product of the root bounds.
In the Noether-normalization application, `Y = Fin s → K`. -/
theorem card_le_of_finite_projection (S : Finset (I → K)) (π : (I → K) → Y)
    (P : Y → I → Polynomial K) (d : I → ℕ)
    (hP : ∀ y i, P y i ≠ 0) (hdeg : ∀ y i, (P y i).natDegree ≤ d i)
    (hS : ∀ x ∈ S, ∀ i, (P (π x) i).eval (x i) = 0) :
    S.card ≤ Fintype.card Y * ∏ i, d i := by
  have hfiber (y : Y) : (S.filter fun x => π x = y).card ≤ ∏ i, d i := by
    calc
      _ ≤ (Finset.univ.filter fun x : I → K => ∀ i, (P y i).eval (x i) = 0).card := by
        apply Finset.card_le_card
        intro x hx
        have hxS := (Finset.mem_filter.mp hx).1
        have hxπ := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hxπ] using hS x hxS⟩
      _ ≤ ∏ i, (P y i).natDegree := card_coordinate_roots_le (P y) (hP y)
      _ ≤ ∏ i, d i := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hdeg y i)
  calc
    _ = ∑ y, (S.filter fun x => π x = y).card := by
      symm
      simpa using Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ : Finset Y) π
    _ ≤ ∑ _y : Y, ∏ i, d i := Finset.sum_le_sum fun y _ => hfiber y
    _ = Fintype.card Y * ∏ i, d i := by simp

/-- The precise prime-field-shaped conclusion used by the proposed lower-bound route. -/
theorem card_le_pow_of_finite_projection {s : ℕ} (S : Finset (I → K))
    (π : (I → K) → (Fin s → K)) (P : (Fin s → K) → I → Polynomial K) (d : I → ℕ)
    (hP : ∀ y i, P y i ≠ 0) (hdeg : ∀ y i, (P y i).natDegree ≤ d i)
    (hS : ∀ x ∈ S, ∀ i, (P (π x) i).eval (x i) = 0) :
    S.card ≤ Fintype.card K ^ s * ∏ i, d i := by
  simpa using card_le_of_finite_projection S π P d hP hdeg hS

#print axioms card_coordinate_roots_le
#print axioms card_le_of_finite_projection
#print axioms card_le_pow_of_finite_projection

end Erdos571LowerAudit
