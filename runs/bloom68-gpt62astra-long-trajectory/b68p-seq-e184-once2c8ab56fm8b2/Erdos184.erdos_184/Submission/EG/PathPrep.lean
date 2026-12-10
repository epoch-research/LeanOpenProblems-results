import Submission.EG.PathPrepPartition

/-! A linear partition into vertex-simple paths with at most two ends at any
vertex. Arm reversals transfer endpoints, so a path at an overloaded vertex
can be absorbed by reinserting its edges into the other paths. -/

namespace EG

open PathPrep in
/-- A partition into at most `W.card` paths, with at most two endpoint
occurrences per vertex, including ends of single edges. -/
theorem path_partition_bounded {W : Finset ℕ} {E : Edges} (h : On W E) :
    ∃ P : List (List ℕ), P.length ≤ W.card ∧
      (∀ l ∈ P, l.Nodup ∧ 2 ≤ l.length ∧ l.toFinset ⊆ W) ∧
      (P.map edgesOf).Pairwise Disjoint ∧ (P.map edgesOf).foldr (· ∪ ·) ∅ = E ∧
      ∀ v, pathEndpointCount P v ≤ 2 := by
  obtain ⟨P,hv,he,hcap,_⟩ := partition h
  have hs := sum_load (fun l hl => valid_of (hv l hl))
  have hc : ∑ v ∈ W, load P v ≤ ∑ _v ∈ W, 2 := Finset.sum_le_sum fun v _ => hcap v
  rw [hs] at hc; simp at hc
  exact ⟨P,by omega,hv,disjoint_of_nodup (he.symm ▸ E.nodup), by rw [foldr_edges, he, Finset.val_toFinset],
    fun v => by rw [endpointCount_eq]; exact hcap v⟩

end EG
