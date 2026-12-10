import Submission.Proof.F160ScaffoldData

set_option autoImplicit false
set_option maxHeartbeats 0
namespace F160.Scaffold
open Finset Upper
open scoped Classical
attribute [local instance 2000] Upper.graphDecidable
universe u
variable {V : Type u} [Fintype V]

/-- Hall's inequalities follow from the actual pool sizes; no disjoint pools
or separate-shore injection is assumed. -/
theorem distinct_representatives {ι : Type*} [Fintype ι] (P : ι → Finset V)
    (hP : ∀ i, Fintype.card ι ≤ (P i).card) :
    ∃ w : ι → V, Function.Injective w ∧ ∀ i, w i ∈ P i := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' P).1
  intro S
  by_cases hS : S.Nonempty
  · obtain ⟨i,hi⟩ := hS
    exact (card_le_univ S).trans ((hP i).trans (card_le_card (subset_biUnion_of_mem P hi)))
  · simp [not_nonempty_iff_eq_empty.1 hS]

/-- Globally injective outer scaffold from a real DRC set. -/
theorem copy_of_good_set (G : SimpleGraph V) (A : Finset V) (hA : 8 ≤ A.card)
    (hgood : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 24 ≤ codeg G a b) :
    Nonempty (graph.Copy G) := by
  obtain ⟨S,hSA,hS⟩ := exists_subset_card_eq hA
  let e := S.equivFinOfCardEq hS
  let b : Fin 8 → V := fun i => (e.symm i).val
  have hb : Function.Injective b := Subtype.val_injective.comp e.symm.injective
  have hbA (i : Fin 8) : b i ∈ A := hSA (e.symm i).property
  let used : Finset V := univ.image b
  have hused : used.card ≤ 8 := (card_image_le).trans (by simp)
  let P : Fin 16 → Finset V := fun i => common G (b (left i)) (b (right i)) \ used
  have hP (i : Fin 16) : 16 ≤ (P i).card := by
    have h24 := hgood _ (hbA (left i)) _ (hbA (right i)) (hb.ne (endpoint_distinct i))
    have hcard := card_sdiff_add_card_inter (common G (b (left i)) (b (right i))) used
    have hinter : (common G (b (left i)) (b (right i)) ∩ used).card ≤ 8 :=
      (card_le_card inter_subset_right).trans hused
    change 24 ≤ (common G (b (left i)) (b (right i))).card at h24
    dsimp [P]; omega
  obtain ⟨w,hw,hwP⟩ := distinct_representatives P (by simpa using hP)
  have hedge (i : Fin 16) : G.Adj (b (left i)) (w i) ∧ G.Adj (b (right i)) (w i) :=
    (mem_common _ _ _ _).1 (mem_sdiff.1 (hwP i)).1
  have hcross (i : Fin 8) (j : Fin 16) : b i ≠ w j := by
    intro he
    have hm : w j ∈ used := by rw [← he]; exact mem_image_of_mem b (mem_univ i)
    exact (mem_sdiff.1 (hwP j)).2 hm
  let f : graph.Copy G := {
    toHom := {
      toFun := fun v => Sum.elim b w (tag v)
      map_rel' := by
        intro a c hac
        have h := edge_tags a c hac
        cases ha : tag a with
        | inl p => cases hc : tag c with
          | inl q => simp only [ha,hc,incident] at h
          | inr j =>
            have hp : p = left j ∨ p = right j := by simpa only [ha,hc,incident] using h
            rcases hp with rfl | rfl
            · exact (hedge j).1
            · exact (hedge j).2
        | inr j => cases hc : tag c with
          | inl p =>
            have hp : p = left j ∨ p = right j := by simpa only [ha,hc,incident] using h
            rcases hp with rfl | rfl
            · exact (hedge j).1.symm
            · exact (hedge j).2.symm
          | inr k => simp only [ha,hc,incident] at h }
    injective' := (hb.sumElim hw hcross).comp tag_injective }
  exact ⟨f⟩

/-- Unconditional all-host 24/31 scaffold forcing, NOT the full-source endpoint. -/
theorem copy_of_dense (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (he : 12 * Fintype.card V * Real.sqrt (Fintype.card V) < (G.edgeFinset.card : ℝ)) :
    Nonempty (graph.Copy G) := by
  obtain ⟨A,hA,hgood⟩ := good_eight_of_dense G hn he
  exact copy_of_good_set G A hA hgood
end F160.Scaffold
