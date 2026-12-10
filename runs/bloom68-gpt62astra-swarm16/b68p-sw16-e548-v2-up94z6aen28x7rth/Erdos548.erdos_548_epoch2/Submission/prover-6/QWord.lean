import Submission.QueueDefs

/-! The host words into which failed arrangements are encoded are exactly its permutations. -/

namespace Queue548

universe u
variable (V : Type u) [Fintype V]

open scoped Classical

private noncomputable def wordEquiv : Word V ≃ ↥((Finset.univ : Finset V).toList.permutations.toFinset) :=
  Equiv.subtypeEquivProp (by
    funext L
    apply propext
    rw [List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe, Finset.coe_toList])

instance finiteWord : Finite (Word V) := Finite.of_equiv _ (wordEquiv V).symm

theorem card_word : Nat.card (Word V) = (Fintype.card V).factorial := by
  classical
  rw [Nat.card_congr (wordEquiv V), Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup (List.nodup_permutations _ (Finset.nodup_toList _)),
    List.length_permutations, Finset.length_toList, Finset.card_univ]

end Queue548
