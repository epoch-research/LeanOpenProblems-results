import Submission.Proof.SingleWeakSplitting
import Submission.Proof.SingleWeakRedundant

/-! Actual whole-neighborhood choices, with fixed independent lists. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable
variable {V : Type*} [Fintype V]

noncomputable def possibleMiddles (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4)
    (p A : V) : Finset V := univ.filter fun z => (centers G K C H role (fun _ => z) p A).Nonempty

lemma centers_ne_iff_middle (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4)
    (B : V → V) (p A : V) :
    (centers G K C H role B p A).Nonempty ↔ B p ∈ possibleMiddles G K C H role p A := by
  simp only [possibleMiddles,mem_filter,mem_univ,true_and]
  rfl

lemma possibleMiddles_subset (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p A : V) :
    possibleMiddles G K C H role p A ⊆ K.neighborFinset p := by
  intro z hz
  obtain ⟨b,hb⟩ := (mem_filter.1 hz).2
  have h := ((mem_centers G K C H role (fun _ => z) p A b).1 hb).1
  simpa using h.2.2.2.1

lemma center_sum_le (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ) (role : V → Fin 4) (p A : V) :
    (∑ z : V, (centers G K C H role (fun _ => z) p A).card) ≤
      C * (possibleMiddles G K C H role p A).card := by
  calc
    _ = ∑ z ∈ possibleMiddles G K C H role p A, (centers G K C H role (fun _ => z) p A).card := by
      symm
      apply sum_subset (subset_univ _)
      intro z _ hz
      have hn : ¬ (centers G K C H role (fun _ => z) p A).Nonempty := by simpa [possibleMiddles] using hz
      simp [not_nonempty_iff_eq_empty.1 hn]
    _ ≤ ∑ _z ∈ possibleMiddles G K C H role p A, C :=
      sum_le_sum (fun z _ => (centers_card G K hKG C H role (fun _ => z) p A).trans (Nat.sub_le _ _))
    _ = _ := by simp [mul_comm]

lemma gamma_incidence_prob (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p A : V) :
    (middleLaw K).prob (fun B => (centers G K C H role B p A).Nonempty) =
      ((possibleMiddles G K C H role p A).card : ℝ) / K.degree p := by
  let S := possibleMiddles G K C H role p A
  have hp : (fun B : V → V => (centers G K C H role B p A).Nonempty) = (fun B => B p ∈ S) := by
    funext B
    exact propext (centers_ne_iff_middle G K C H role B p A)
  rw [hp,middleLaw,FiniteLaw.independent_one]
  by_cases hN : (K.neighborFinset p).Nonempty
  · rw [neighborLaw,dif_pos hN,FiniteLaw.uniform_prob]
    have he : (K.neighborFinset p).filter (fun z => z ∈ S) = S := by
      rw [filter_mem_eq_inter,inter_eq_right.mpr (possibleMiddles_subset G K C H role p A)]
    congr 1
    · congr 1
      apply congrArg Finset.card
      ext z
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hz => possibleMiddles_subset G K C H role p A hz)
  · have hS : S = ∅ := by
      apply subset_empty.1
      exact (possibleMiddles_subset G K C H role p A).trans (by rw [not_nonempty_iff_eq_empty.1 hN])
    change possibleMiddles G K C H role p A = ∅ at hS
    simp [S,hS,FiniteLaw.prob]

lemma gamma_incidence_mass (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p A : V) :
    (K.degree p : ℝ) * (middleLaw K).prob (fun B => (centers G K C H role B p A).Nonempty) =
      (possibleMiddles G K C H role p A).card := by
  rw [gamma_incidence_prob]
  by_cases hp : K.degree p = 0
  · have hs : (possibleMiddles G K C H role p A).card = 0 := by
      have h := card_le_card (possibleMiddles_subset G K C H role p A)
      rw [K.card_neighborFinset_eq_degree,hp] at h
      omega
    simp [hp,hs]
  · exact mul_div_cancel₀ _ (by exact_mod_cast hp)


end SingleWeak
