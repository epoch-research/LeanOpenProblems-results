import Submission.E713.PrismCutDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
namespace Erdos713Partial.Prism

/-- Overwrite the prescribed vertices and save their original colors in eight slots.
The two pieces of data determine the original coloring, even if some slots coincide. -/
private theorem card_le_mul_matching {V I : Type} [Fintype V] (p : I → Fin 8 → V) (i : I)
    (h : ∀ j k, p i j = p i k → min j.val 4 = min k.val 4) :
    Nat.card (V → Fin 5) ≤ 5^8 * num (fun c ↦ MatchColor p c i) := by
  classical
  let role (j : Fin 8) : Fin 5 := ⟨min j.val 4, lt_of_le_of_lt (min_le_right ..) (by decide)⟩
  have compat : Function.FactorsThrough role (p i) := fun j k hjk ↦ Fin.ext (h j k hjk)
  let Good := {c : V → Fin 5 // MatchColor p c i}
  let encode (c : V → Fin 5) : (Fin 8 → Fin 5) × Good :=
    (c ∘ p i, ⟨Function.extend (p i) role c, fun j ↦ congrArg Fin.val (compat.extend_apply c j)⟩)
  have inj : Function.Injective encode := by
    intro c d he
    funext v
    by_cases hv : ∃ j, p i j = v
    · obtain ⟨j, rfl⟩ := hv
      exact congrFun (congrArg Prod.fst he) j
    · have hv' := congrArg (fun z : (Fin 8 → Fin 5) × Good ↦ z.2.val v) he
      simpa only [encode, Function.extend_apply' _ _ _ hv] using hv'
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Good, num] using
    Nat.card_le_card_of_injective encode inj

/-- Double count the matching (index, coloring) pairs and take a coloring at least
as good as the average. All cardinality comparisons are multiplicative. -/
theorem cutLemma : CutLemma := by
  classical
  intro V I _ _ p h
  have swap : (∑ i, num (fun c ↦ MatchColor p c i)) = ∑ c, num (MatchColor p c) := by
    simp only [num, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    exact Finset.sum_comm
  have total : (∑ _c : V → Fin 5, Nat.card I) ≤ ∑ c, 5^8 * num (MatchColor p c) := calc
    (∑ _c : V → Fin 5, Nat.card I) = ∑ _i : I, Nat.card (V → Fin 5) := by
      simp [Nat.card_eq_fintype_card, Nat.mul_comm]
    _ ≤ ∑ i, 5^8 * num (fun c ↦ MatchColor p c i) :=
      sum_le_sum fun i _ ↦ card_le_mul_matching p i (h i)
    _ = _ := by simp only [← Finset.mul_sum, swap]
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le univ_nonempty total
  exact ⟨c, hc⟩

/-- Expose the matching indices as a finset: `↥kept` is the restricted finite
index type and membership supplies its color constraints. -/
theorem CutLemma.exists_kept_finset (cut : CutLemma) {V I : Type} [Fintype V] [Fintype I]
    (p : I → Fin 8 → V) (h : ∀ i j k, p i j = p i k → min j.val 4 = min k.val 4) :
    ∃ (c : V → Fin 5) (kept : Finset I),
      (∀ i, i ∈ kept ↔ MatchColor p c i) ∧ Nat.card I ≤ 5^8 * kept.card := by
  classical
  obtain ⟨c, hc⟩ := cut p h
  refine ⟨c, univ.filter (MatchColor p c), fun i ↦ by simp, ?_⟩
  simpa only [num, Nat.card_eq_fintype_card, Fintype.card_subtype] using hc

end Erdos713Partial.Prism
