import Submission.HeavyDefs

/-! # Choosing routes with private interiors -/

namespace Erdos571.Heavy

open Finset Function

/-- Choose one route per index, avoiding `W` and the interiors of all other chosen routes. -/
theorem exists_private_routes {V I : Type*} [Fintype I] (W : Finset V)
    (G : SimpleGraph V) (j Q : ℕ) (src dst : I → V)
    (h : ∀ i, Rich G j Q (src i) (dst i))
    (hQ : W.card + Fintype.card I * (j + 1) ≤ Q) :
    ∃ r : ∀ i, Route G j (src i) (dst i),
      (∀ i, Disjoint (r i).inside W) ∧
        Pairwise (fun i i' => Disjoint (r i).inside (r i').inside) := by
  classical
  have hsize {x y : V} (r : Route G j x y) : r.inside.card ≤ j + 1 := by
    unfold Route.inside
    exact card_image_le.trans ((card_filter_le ..).trans_eq (by simp))
  have build (s : Finset I) :
      ∃ r : ∀ i, Route G j (src i) (dst i),
        (∀ i ∈ s, Disjoint (r i).inside W) ∧
          (s : Set I).PairwiseDisjoint (fun i => (r i).inside) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun i => (h i ∅ (by simp)).choose, by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨r, hrW, hrD⟩ := ih
      let used := s.biUnion fun i => (r i).inside
      have hused : used.card ≤ s.card * (j + 1) :=
        card_biUnion_le_card_mul _ _ _ (fun i _ => hsize (r i))
      have hbudget : (W ∪ used).card ≤ Q := calc
        _ ≤ W.card + used.card := card_union_le ..
        _ ≤ W.card + Fintype.card I * (j + 1) :=
          Nat.add_le_add_left (hused.trans (Nat.mul_le_mul_right _ (card_le_univ s))) _
        _ ≤ Q := hQ
      obtain ⟨p, hp⟩ := h a _ hbudget
      have hp' : Disjoint p.inside W ∧ ∀ i ∈ s, Disjoint p.inside (r i).inside := by
        simpa only [used, disjoint_union_right, disjoint_biUnion_right] using hp
      let r' := update r a p
      have hself : r' a = p := update_self ..
      have hold {i : I} (hi : i ∈ s) : r' i = r i :=
        update_of_ne (ne_of_mem_of_not_mem hi ha) ..
      refine ⟨r', ?_, ?_⟩
      · rw [forall_mem_insert, hself]
        exact ⟨hp'.1, fun i hi => by simpa only [hold hi] using hrW i hi⟩
      · rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem ha]
        exact ⟨hrD.mono_on (fun i hi => by rw [hold hi]),
          fun i hi => by simpa only [hself, hold hi] using hp'.2 i hi⟩
  obtain ⟨r, hrW, hrD⟩ := build univ
  exact ⟨r, fun i => hrW i (mem_univ i), fun i k hik => hrD (mem_univ i) (mem_univ k) hik⟩

end Erdos571.Heavy
