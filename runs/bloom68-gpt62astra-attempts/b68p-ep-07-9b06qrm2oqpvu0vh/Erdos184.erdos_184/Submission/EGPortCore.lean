import Submission.EGBase

/-! # Pruning a two-ended port system

Delete a deficient path or hub, keeping a strict surplus in the sum of the
smaller of the two remaining list sizes. Deleting a hub decreases this sum
by at most its number of *distinct* incident paths (not its multiplicity).
-/

namespace EG.Port

open Finset

variable {I V : Type*} [DecidableEq I] [DecidableEq V]

/-- The smaller of the two numbers of available hubs in `B`. -/
def width (U : I → Bool → Finset V) (B : Finset V) (p : I) : ℕ :=
  min ((U p false ∩ B).card) ((U p true ∩ B).card)

/-- Active paths incident to `h` at either end. -/
def incident (U : I → Bool → Finset V) (P : Finset I) (h : V) : Finset I :=
  P.filter fun p ↦ h ∈ U p false ∪ U p true

omit [DecidableEq I] in
private theorem eraseLoss (U : I → Bool → Finset V) (P : Finset I) (B : Finset V) (h : V) :
    (∑ p ∈ P, width U B p) ≤
      (∑ p ∈ P, width U (B.erase h) p) + (incident U P h).card := by
  classical
  rw [incident, card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  simp only [width, inter_erase]
  have step (A : Finset V) : A.card ≤ (A.erase h).card + 1 := by
    by_cases ha : h ∈ A
    · exact (card_erase_add_one ha).ge
    · simp [erase_eq_of_notMem ha]
  by_cases hi : h ∈ U p false ∪ U p true
  · rw [if_pos hi]; have := step (U p false ∩ B); have := step (U p true ∩ B); omega
  · have hf : h ∉ U p false ∩ B := fun hm ↦ hi (mem_union_left _ (mem_inter.mp hm).1)
    have ht : h ∉ U p true ∩ B := fun hm ↦ hi (mem_union_right _ (mem_inter.mp hm).1)
    simp [hi, erase_eq_of_notMem hf, erase_eq_of_notMem ht]

/-- A bipartite core with both end-list sizes at least `s` and at least `r`
distinct witness paths at every hub. No degree upper bound is needed. -/
theorem core (U : I → Bool → Finset V) (s r : ℕ) (P : Finset I) (B : Finset V)
    (hsurplus : s * P.card + r * B.card < ∑ p ∈ P, width U B p) :
    ∃ Q ⊆ P, ∃ C ⊆ B, Q.Nonempty ∧
      (∀ p ∈ Q, ∀ e, s ≤ (U p e ∩ C).card) ∧
      ∀ h ∈ C, r ≤ (incident U Q h).card := by
  classical
  by_cases hp : ∀ p ∈ P, s ≤ width U B p
  · by_cases hb : ∀ h ∈ B, r ≤ (incident U P h).card
    · refine ⟨P, Subset.rfl, B, Subset.rfl, ?_, ?_, hb⟩
      · by_contra! he
        simp [he] at hsurplus
      · intro p hm e
        have hh := le_min_iff.mp (hp p hm)
        cases e <;> first | exact hh.1 | exact hh.2
    · push Not at hb
      obtain ⟨h, hh, hsmall⟩ := hb
      have hc := card_erase_add_one hh
      have hsur : s * P.card + r * (B.erase h).card < ∑ p ∈ P, width U (B.erase h) p := by
        have hl := eraseLoss U P B h
        rw [← hc, Nat.mul_add, Nat.mul_one] at hsurplus
        omega
      obtain ⟨Q, hQ, C, hC, hrest⟩ := core U s r P (B.erase h) hsur
      exact ⟨Q, hQ, C, hC.trans (erase_subset ..), hrest⟩
  · push Not at hp
    obtain ⟨p, hp, hsmall⟩ := hp
    have hc := card_erase_add_one hp
    have hsur : s * (P.erase p).card + r * B.card < ∑ q ∈ P.erase p, width U B q := by
      have hl := sum_erase_add P (width U B) hp
      rw [← hc, Nat.mul_add, Nat.mul_one] at hsurplus
      omega
    obtain ⟨Q, hQ, C, hC, hrest⟩ := core U s r (P.erase p) B hsur
    exact ⟨Q, hQ.trans (erase_subset ..), C, hC, hrest⟩
termination_by P.card + B.card
decreasing_by all_goals omega

end EG.Port
