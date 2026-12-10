import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # A spanning positive-minimum-degree core

Isolate a vertex of positive degree below the threshold, decreasing the support.
The cost bound is on ordinary (unoriented) edges. -/

namespace Erdos713.BaseFinish713
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Peel on the original vertex type: isolates, including new ones, are allowed. -/
theorem peel_low (B : SimpleGraph V) [Fintype B.edgeSet] (t : ℕ) :
    ∃ G : SimpleGraph V, G ≤ B ∧ (∀ v, 0 < G.degree v → t ≤ G.degree v) ∧
      B.edgeFinset.card ≤ G.edgeFinset.card + t * Fintype.card V := by
  suffices aux : ∀ k (A : SimpleGraph V), Nat.card A.support = k →
      ∃ G : SimpleGraph V, G ≤ A ∧ (∀ v, 0 < G.degree v → t ≤ G.degree v) ∧
        Nat.card A.edgeSet ≤ Nat.card G.edgeSet + t*k by
    obtain ⟨G, hG, hm, he⟩ := aux _ B rfl
    refine ⟨G, hG, hm, ?_⟩
    have hs : Nat.card B.support ≤ Fintype.card V := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le (· ∈ B.support)
    simpa only [edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card] using
      he.trans (Nat.add_le_add_left (Nat.mul_le_mul_left t hs) _)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hk
    by_cases hm : ∀ v, 0 < A.degree v → t ≤ A.degree v
    · exact ⟨A, le_rfl, hm, Nat.le_add_right ..⟩
    push Not at hm
    obtain ⟨v,hv,hlt⟩ := hm
    have hs := (A.degree_pos_iff_mem_support v).mp hv
    have hp : 0 < Fintype.card A.support := Fintype.card_pos_iff.mpr ⟨⟨v,hs⟩⟩
    rw [← Nat.card_eq_fintype_card] at hp
    let A' := A.deleteIncidenceSet v
    have hk' : Nat.card A'.support < k := by
      have h := A.card_support_deleteIncidenceSet hs
      simp only [← Nat.card_eq_fintype_card] at h
      change Nat.card A'.support ≤ _ at h
      omega
    obtain ⟨G,hG,hm,he⟩ := ih _ hk' A' rfl
    have he' := A.card_edgeFinset_deleteIncidenceSet v
    simp only [edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card] at he'
    change Nat.card A'.edgeSet = _ at he'
    have hcost := Nat.mul_le_mul_left t (Nat.succ_le_of_lt hk')
    rw [Nat.mul_succ] at hcost
    exact ⟨G,hG.trans (A.deleteIncidenceSet_le v),hm,by omega⟩

end Erdos713.BaseFinish713
