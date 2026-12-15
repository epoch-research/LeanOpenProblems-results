import Submission.ThetaFamilyThreeUpper

/-!
# Choosing neighbors from different tree branches

The blow-up argument for theta graphs requires picking one vertex for each
of several leaves, while avoiding an already embedded graph and using
pairwise different first-level tree branches.  We record this as an
abstract finite selection lemma.  No graph or asymptotic hypotheses are
hidden in the statement.
-/

open Finset
open scoped Classical

namespace E571ThetaFamilySelection

/-- If every candidate set contains more vertices than the forbidden set
outside any choice of fewer than `p` labels, one can pick a candidate for
each index, avoiding the forbidden set and using pairwise distinct labels. -/
theorem select_of_group_avoidance {V L : Type*} [DecidableEq V] [DecidableEq L]
    (p : ℕ) (A : Fin p → Finset V) (forbidden : Finset V) (label : V → L)
    (havoid : ∀ i (I : Finset L), I.card < p →
      forbidden.card < ((A i).filter fun x => label x ∉ I).card) :
    ∃ f : Fin p → V, (∀ i, f i ∈ A i ∧ f i ∉ forbidden) ∧
      Function.Injective (fun i => label (f i)) := by
  classical
  let S (i : Fin p) : Finset L := ((A i) \ forbidden).image label
  have hS : ∀ i, p ≤ (S i).card := by
    intro i
    by_contra hn
    have hsmall : (S i).card < p := by omega
    have hsub : (A i).filter (fun x => label x ∉ S i) ⊆ forbidden := by
      intro x hx
      obtain ⟨hxA, hxnot⟩ := Finset.mem_filter.mp hx
      by_contra hxforbid
      apply hxnot
      exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxforbid⟩, rfl⟩
    have hcard := Finset.card_le_card hsub
    have hlarge := havoid i (S i) hsmall
    omega
  obtain ⟨g, hginj, hgmem⟩ :=
    E571ThetaFamilyThreeUpper.distinct_representatives_of_large_fibers p S hS
  have hwitness : ∀ i, ∃ x, x ∈ A i \ forbidden ∧ label x = g i := by
    intro i
    exact Finset.mem_image.mp (hgmem i)
  let f (i : Fin p) : V := Classical.choose (hwitness i)
  have hf (i : Fin p) : f i ∈ A i \ forbidden ∧ label (f i) = g i :=
    Classical.choose_spec (hwitness i)
  refine ⟨f, ?_, ?_⟩
  · intro i
    exact Finset.mem_sdiff.mp (hf i).1
  · intro i j hij
    apply hginj
    rw [← (hf i).2, ← (hf j).2]
    exact hij

/-- A threshold formulation: the number of usable candidates outside any
`p-1` labels exceeds the number of forbidden vertices. -/
theorem select_of_group_threshold {V L : Type*} [DecidableEq V] [DecidableEq L]
    (p D : ℕ) (A : Fin p → Finset V) (forbidden : Finset V) (label : V → L)
    (hforbidden : forbidden.card < D)
    (hlarge : ∀ i (I : Finset L), I.card < p →
      D ≤ ((A i).filter fun x => label x ∉ I).card) :
    ∃ f : Fin p → V, (∀ i, f i ∈ A i ∧ f i ∉ forbidden) ∧
      Function.Injective (fun i => label (f i)) :=
  select_of_group_avoidance p A forbidden label (fun i I hI =>
    lt_of_lt_of_le hforbidden (hlarge i I hI))

end E571ThetaFamilySelection
