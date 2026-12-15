import FormalConjecturesUtil

/-!
Partial results related to Erdős problem 723.  These declarations do not use
or assume the conjecture or its negation.
-/

open Configuration
open scoped LinearAlgebra.Projectivization

namespace Erdos723Partial

/-- A finite projective plane has order at least two. -/
theorem order_at_least_two {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) : 2 ≤ pp.order := by
  let : ProjectivePlane P L := pp
  exact ProjectivePlane.one_lt_order P L

/-- The conjectured conclusion holds for planes of order less than six. -/
theorem small_order_prime_power {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (hsmall : pp.order < 6) : IsPrimePow pp.order := by
  have h := order_at_least_two pp
  have hc : pp.order = 2 ∨ pp.order = 3 ∨ pp.order = 4 ∨ pp.order = 5 := by omega
  rcases hc with he | he | he | he
  all_goals
    rw [he]
    first
    | decide
    | exact Nat.Prime.isPrimePow (by norm_num)

/-- A counterexample to the conjecture must have order at least six. -/
theorem counterexample_order_at_least_six {P L : Type} [Membership P L]
    [Fintype P] [Fintype L] (pp : ProjectivePlane P L)
    (hbad : ¬ IsPrimePow pp.order) : 6 ≤ pp.order := by
  by_contra h
  exact hbad (small_order_prime_power pp (by omega))

/-- Any counterexample has at least 43 points and at least 43 lines. -/
theorem counterexample_card_at_least_43 {P L : Type} [Membership P L]
    [Fintype P] [Fintype L] (pp : ProjectivePlane P L)
    (hbad : ¬ IsPrimePow pp.order) : 43 ≤ Fintype.card P ∧ 43 ≤ Fintype.card L := by
  let : ProjectivePlane P L := pp
  have h := counterexample_order_at_least_six pp hbad
  constructor
  · rw [ProjectivePlane.card_points P L]
    nlinarith
  · rw [ProjectivePlane.card_lines P L]
    nlinarith

abbrev FieldPoint (K : Type) [Field K] := ℙ K (Fin 3 → K)

variable (K : Type) [Field K] [Fintype K]

noncomputable instance : Fintype (FieldPoint K) := Fintype.ofFinite _

/-- The usual plane over a finite field has `|K|² + |K| + 1` points. -/
theorem field_plane_card :
    Fintype.card (FieldPoint K) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  have hdim : Module.finrank K (Fin 3 → K) = 3 := by simp
  have hc := Projectivization.card_of_finrank K (Fin 3 → K) hdim
  simp [Nat.card_eq_fintype_card, Finset.sum_range_succ] at hc
  nlinarith

variable [DecidableEq K]

/-- The order of the usual plane over a finite field is the field's cardinality. -/
theorem field_plane_order :
    ProjectivePlane.order (FieldPoint K) (FieldPoint K) = Fintype.card K := by
  have hc := ProjectivePlane.card_points (FieldPoint K) (FieldPoint K)
  rw [field_plane_card K] at hc
  nlinarith

/-- The conjectured conclusion holds for the standard plane over any finite field. -/
theorem field_plane_isPrimePow :
    IsPrimePow (ProjectivePlane.order (FieldPoint K) (FieldPoint K)) := by
  rw [field_plane_order K]
  exact FiniteField.isPrimePow_card K

/-- Every prime power is the order of some finite projective plane. -/
theorem prime_power_realizable (n : ℕ) (hn : IsPrimePow n) :
    ∃ (P L : Type) (mem : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (pp : @ProjectivePlane P L mem), @ProjectivePlane.order P L mem pp = n := by
  classical
  have hField : Nonempty (Field (Fin n)) :=
    Fintype.nonempty_field_iff.mpr (by simpa using hn)
  let : Field (Fin n) := Classical.choice hField
  let P := FieldPoint (Fin n)
  let mem : Membership P P := inferInstance
  let pp : @ProjectivePlane P P mem := inferInstance
  refine ⟨P, P, mem, inferInstance, inferInstance, pp, ?_⟩
  change ProjectivePlane.order (FieldPoint (Fin n)) (FieldPoint (Fin n)) = n
  simpa using field_plane_order (Fin n)

end Erdos723Partial
