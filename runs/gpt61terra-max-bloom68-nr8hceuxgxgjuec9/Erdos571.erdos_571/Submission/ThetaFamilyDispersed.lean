import Submission.ThetaFamilyGluing
import Submission.ThetaFamilySelection

/-!
# The dispersed-neighborhood theta embedding step

This is the embedding step in a rooted-tree layer argument.  A collection
of root-to-tip paths is grouped by first branch.  If every leaf of a second
spider has enough neighbors outside any `p-1` groups and outside that
spider, then the two systems can be glued to give a copy of the theta
graph.  All hypotheses needed for disjointness are explicit.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaFamily

set_option maxHeartbeats 1000000 in
/-- An abstract version of the dispersed case of the blow-up method.
The root paths have a common start and meet different groups only at that
root.  The candidate-neighbor assumption is expressed with finite sets so
it can later be obtained by a counting argument. -/
theorem theta_contained_of_dispersed_tips
    {V L : Type*} [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) (t s p : ℕ) (hk : 2 ≤ t+1+s) (hp : 0 < p)
    (A forbidden : Finset V) (label : V → L) (root : V)
    (P : V → Fin (t+1) → V) (R : Fin p → Fin (s+1) → V)
    (hroot : ∀ w ∈ A, P w ⟨0, by omega⟩ = root)
    (htip : ∀ w ∈ A, P w ⟨t, by omega⟩ = w)
    (hP_adj : ∀ w ∈ A, ∀ u v, (pathGraph (t+1)).Adj u v → G.Adj (P w u) (P w v))
    (hP_meet : ∀ w ∈ A, ∀ w' ∈ A, ∀ u v, P w u = P w' v →
      u = v ∧ (u.val = 0 ∨ label w = label w'))
    (hR : BranchData G s p R)
    (hseparate : ∀ w ∈ A, w ∉ forbidden → ∀ j u v, P w u ≠ R j v)
    (havoid : ∀ i (I : Finset L), I.card < p → forbidden.card <
      (((A.filter fun w => G.Adj w (R i ⟨s, by omega⟩)).filter
        fun w => label w ∉ I).card)) :
    (theta (t+1+s) hk p).IsContained G := by
  classical
  let C (i : Fin p) : Finset V := A.filter fun w => G.Adj w (R i ⟨s, by omega⟩)
  obtain ⟨w, hw, hlabels⟩ :=
    E571ThetaFamilySelection.select_of_group_avoidance p C forbidden label havoid
  have hwA (i : Fin p) : w i ∈ A := (Finset.mem_filter.mp (hw i).1).1
  let left : Fin p → Fin (t+1) → V := fun i => P (w i)
  have hleft : BranchData G t p left := by
    refine ⟨?_, ?_, ?_⟩
    · intro i u v huv
      exact hP_adj (w i) (hwA i) u v huv
    · intro i j u v heq
      obtain ⟨huv, hcase⟩ := hP_meet (w i) (hwA i) (w j) (hwA j) u v heq
      exact ⟨huv, hcase.imp_right (fun h => hlabels h)⟩
    · intro i j
      exact (hroot (w i) (hwA i)).trans (hroot (w j) (hwA j)).symm
  have hdisjoint : ∀ i j u v, left i u ≠ R j v := by
    intro i j u v
    exact hseparate (w i) (hwA i) (hw i).2 j u v
  have hjoin : ∀ i, G.Adj (left i ⟨t, by omega⟩) (R i ⟨s, by omega⟩) := by
    intro i
    change G.Adj (P (w i) ⟨t, by omega⟩) _
    rw [htip (w i) (hwA i)]
    exact (Finset.mem_filter.mp (hw i).1).2
  exact theta_contained_of_joined_branches G t s p hk hp left R hleft hR hdisjoint hjoin

/-- Contrapositive: in a theta-free graph a separated rooted spider must
have a tip whose candidate neighborhood is concentrated in fewer than `p`
first-level tree branches after excluding at most `forbidden.card` vertices. -/
theorem dispersed_tips_obstruction
    {V L : Type*} [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) (t s p : ℕ) (hk : 2 ≤ t+1+s) (hp : 0 < p)
    (A forbidden : Finset V) (label : V → L) (root : V)
    (P : V → Fin (t+1) → V) (R : Fin p → Fin (s+1) → V)
    (hroot : ∀ w ∈ A, P w ⟨0, by omega⟩ = root)
    (htip : ∀ w ∈ A, P w ⟨t, by omega⟩ = w)
    (hP_adj : ∀ w ∈ A, ∀ u v, (pathGraph (t+1)).Adj u v → G.Adj (P w u) (P w v))
    (hP_meet : ∀ w ∈ A, ∀ w' ∈ A, ∀ u v, P w u = P w' v →
      u = v ∧ (u.val = 0 ∨ label w = label w'))
    (hR : BranchData G s p R)
    (hseparate : ∀ w ∈ A, w ∉ forbidden → ∀ j u v, P w u ≠ R j v)
    (hfree : (theta (t+1+s) hk p).Free G) :
    ∃ (i : Fin p) (I : Finset L), I.card < p ∧
      (((A.filter fun w => G.Adj w (R i ⟨s, by omega⟩)).filter
        fun w => label w ∉ I).card) ≤ forbidden.card := by
  classical
  by_contra h
  have havoid : ∀ i (I : Finset L), I.card < p → forbidden.card <
      (((A.filter fun w => G.Adj w (R i ⟨s, by omega⟩)).filter
        fun w => label w ∉ I).card) := by
    intro i I hI
    have hn : ¬ (((A.filter fun w => G.Adj w (R i ⟨s, by omega⟩)).filter
        fun w => label w ∉ I).card) ≤ forbidden.card := by
      intro hc
      exact h ⟨i, I, hI, hc⟩
    omega
  exact hfree (theta_contained_of_dispersed_tips G t s p hk hp A forbidden label root P R
    hroot htip hP_adj hP_meet hR hseparate havoid)

end E571ThetaFamily
