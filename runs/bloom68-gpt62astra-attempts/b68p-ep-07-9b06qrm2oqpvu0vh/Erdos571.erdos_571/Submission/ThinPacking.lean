import Mathlib

namespace Apex571.Thinning
open Finset
open scoped Classical

/-- A largest independent subfamily covers the input by its closed conflict neighborhoods.
The relation includes the diagonal, so `K` bounds each *closed* neighborhood. -/
theorem pack {A : Type*} (T : Finset A) (r : A → A → Prop)
    (hrefl : ∀ a, r a a) (hsymm : ∀ ⦃a b⦄, r a b → r b a) (K : ℕ)
    (hK : ∀ q ∈ T, (T.filter (r q)).card ≤ K) :
    ∃ Q ⊆ T, (Q : Set A).Pairwise (fun a b => ¬ r a b) ∧ T.card ≤ K * Q.card := by
  classical
  let ok (Q : Finset A) := (Q : Set A).Pairwise (fun a b => ¬ r a b)
  let choices := T.powerset.filter ok
  have hne : choices.Nonempty := ⟨∅, by simp [choices, ok]⟩
  obtain ⟨Q, hQ, hmax⟩ := choices.exists_max_image Finset.card hne
  have hsub := mem_powerset.mp (mem_filter.mp hQ).1
  have hpw : (Q : Set A).Pairwise (fun a b => ¬ r a b) := (mem_filter.mp hQ).2
  have cover : ∀ p ∈ T, ∃ q ∈ Q, r q p := by
    intro p hp
    by_contra! hn
    have hout : p ∉ Q := fun h => hn p h (hrefl p)
    have hok : ok (insert p Q) := by
      change (↑(insert p Q) : Set A).Pairwise _
      rw [coe_insert]
      exact hpw.insert (fun q hq _ => ⟨fun h => hn q hq (hsymm h), hn q hq⟩)
    have hh := hmax (insert p Q) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hp hsub), hok⟩)
    rw [card_insert_of_notMem hout] at hh
    omega
  refine ⟨Q, hsub, hpw, ?_⟩
  let nb (q : A) := T.filter (r q)
  calc
    T.card ≤ (Q.biUnion nb).card := by
      apply card_le_card
      intro p hp
      obtain ⟨q, hq, hqp⟩ := cover p hp
      exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hp, hqp⟩⟩
    _ ≤ ∑ q ∈ Q, (nb q).card := card_biUnion_le
    _ ≤ ∑ _q ∈ Q, K := sum_le_sum (fun q hq => hK q (hsub hq))
    _ = K * Q.card := by simp [Nat.mul_comm]

end Apex571.Thinning
