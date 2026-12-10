import FormalConjecturesUtil

/-! # A global coloring retaining a fixed fraction of injective configurations -/

open Finset Function
open scoped Classical

namespace Erdos571

/-- Every fiber of a surjective homomorphism between finite additive groups has
the same cardinality, expressed without division. -/
theorem card_fiber_mul_card_codomain
    {G H : Type*} [Fintype G] [Fintype H] [AddGroup G] [AddGroup H]
    (f : G →+ H) (hf : Function.Surjective f) (y : H) :
    Fintype.card H * (Finset.univ.filter (fun x => f x = y)).card = Fintype.card G := by
  classical
  have heq (z : H) : (Finset.univ.filter (fun x => f x = z)).card =
      (Finset.univ.filter (fun x => f x = y)).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf z) (hf y)
  have hsum := Finset.sum_fiberwise (Finset.univ : Finset G) f (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one] at hsum
  simpa only [heq, Finset.sum_const, Finset.card_univ, smul_eq_mul] using hsum

/-- Evaluation of a coloring at an injective configuration is uniformly distributed.
The equality is written as a natural-number count. -/
theorem card_pattern_colorings
    {V J C : Type*} [Fintype V] [Fintype J] [Fintype C] [AddGroup C]
    (p : J → V) (hp : Function.Injective p) (label : J → C) :
    Fintype.card C ^ Fintype.card J *
      (Finset.univ.filter (fun c : V → C => ∀ j, c (p j) = label j)).card =
        Fintype.card C ^ Fintype.card V := by
  classical
  let ev : (V → C) →+ (J → C) :=
    { toFun := fun c j => c (p j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hev : Function.Surjective ev := by
    intro z
    refine ⟨Function.extend p z (fun _ => 0), ?_⟩
    funext j
    exact hp.extend_apply z (fun _ => 0) j
  have h := card_fiber_mul_card_codomain ev hev label
  simpa only [Fintype.card_fun, ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    funext_iff] using h

/-- A single coloring realizes prescribed colors on at least a `|C|⁻|J|` fraction
of any finite family of injective configurations. Configurations may carry labels
independently; no injectivity assumption on the family index is needed. -/
theorem exists_coloring_large_pattern_family
    {I V J C : Type*} [Fintype V] [Fintype J] [Fintype C] [AddGroup C]
    (P : Finset I) (p : I → J → V) (label : I → J → C)
    (hp : ∀ i ∈ P, Function.Injective (p i)) :
    ∃ c : V → C,
      P.card ≤ Fintype.card C ^ Fintype.card J *
        (P.filter (fun i => ∀ j, c (p i j) = label i j)).card := by
  classical
  let good (c : V → C) : ℕ := (P.filter (fun i => ∀ j, c (p i j) = label i j)).card
  let R := Fintype.card C ^ Fintype.card J
  have hcount : R * (∑ c : V → C, good c) =
      Fintype.card (V → C) * P.card := by
    have htranspose : (∑ c : V → C, good c) =
        ∑ i ∈ P, (Finset.univ.filter (fun c : V → C =>
          ∀ j, c (p i j) = label i j)).card := by
      simp only [good, Finset.card_filter]
      exact Finset.sum_comm
    rw [htranspose, Finset.mul_sum]
    have heq : (∑ i ∈ P, R * (Finset.univ.filter (fun c : V → C =>
        ∀ j, c (p i j) = label i j)).card) =
        ∑ _i ∈ P, Fintype.card C ^ Fintype.card V := by
      apply Finset.sum_congr rfl
      intro i hi
      exact card_pattern_colorings (p i) (hp i hi) (label i)
    rw [heq]
    simp [Nat.mul_comm]
  by_contra h
  push Not at h
  have hlt : (∑ c : V → C, R * good c) <
      ∑ _c : V → C, P.card := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro c hc
    exact h c
  rw [← Finset.mul_sum, hcount] at hlt
  simp at hlt

/-- A three-color partition separates both endpoints from all interior vertices,
while retaining a uniform positive fraction of a family of simple vertex lists. -/
theorem exists_three_coloring_paths
    {I V : Type*} [Fintype V] (m : ℕ) (P : Finset I)
    (p : I → Fin (m + 2) → V)
    (hp : ∀ i ∈ P, Function.Injective (p i)) :
    ∃ c : V → ZMod 3, ∃ Q : Finset I,
      Q ⊆ P ∧ P.card ≤ 3 ^ (m + 2) * Q.card ∧
      ∀ i ∈ Q, c (p i 0) = 0 ∧ c (p i (Fin.last (m + 1))) = 1 ∧
        ∀ j : Fin (m + 2), j ≠ 0 → j ≠ Fin.last (m + 1) → c (p i j) = 2 := by
  classical
  let lab : Fin (m + 2) → ZMod 3 := fun j =>
    if j = 0 then 0 else if j = Fin.last (m + 1) then 1 else 2
  obtain ⟨c, hc⟩ := exists_coloring_large_pattern_family P p (fun _ => lab) hp
  let Q := P.filter (fun i => ∀ j, c (p i j) = lab j)
  refine ⟨c, Q, Finset.filter_subset _ _, ?_, ?_⟩
  · convert! hc using 1 <;> simp [Q]
    congr 1
    ext i
    simp only [Finset.mem_filter]
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    have hlast : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := by
      intro heq
      have := congrArg Fin.val heq
      simp at this
    refine ⟨?_, ?_, ?_⟩
    · simpa [lab] using hi' 0
    · simpa [lab, hlast] using hi' (Fin.last (m + 1))
    · intro j hj0 hjl
      simpa [lab, hj0, hjl] using hi' j

end Erdos571
