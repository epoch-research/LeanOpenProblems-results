import Mathlib

/-! # Finite greedy thinning on the original index set -/
namespace E101.RankHarvest
open Finset
open scoped Classical

variable {ι X : Type*} [PseudoMetricSpace X] (x : ι → X) {r : ℝ}

/-- Keep the new index exactly when no previously kept point is within `r`.
The result covers the input, even when the map of indices to points has ties. -/
theorem greedy_net (hr : 0 ≤ r) (F : Finset ι) :
    ∃ T ⊆ F, (T : Set ι).Pairwise (fun i j => r < dist (x i) (x j)) ∧
      ∀ i ∈ F, ∃ j ∈ T, dist (x i) (x j) ≤ r := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp, by simp⟩
  | @insert a F ha ih =>
    obtain ⟨T, sub, sep, cover⟩ := ih
    by_cases near : ∃ b ∈ T, dist (x a) (x b) ≤ r
    · refine ⟨T, sub.trans (subset_insert ..), sep, fun i hi => ?_⟩
      rcases mem_insert.mp hi with rfl | h
      · exact near
      · exact cover i h
    · refine ⟨insert a T, insert_subset_insert a sub, ?_, fun i hi => ?_⟩
      · rw [coe_insert]; apply sep.insert
        intro b hb _
        have far := lt_of_not_ge (fun h => near ⟨b, hb, h⟩)
        exact ⟨far, dist_comm (x a) (x b) ▸ far⟩
      · rcases mem_insert.mp hi with rfl | h
        · exact ⟨_, mem_insert_self .., (dist_self _).trans_le hr⟩
        · obtain ⟨b, hb, hd⟩ := cover i h
          exact ⟨b, mem_insert_of_mem hb, hd⟩

/-- Each kept point pays for at most `M` original indices. The bound counts
indices, not the cardinality of an image; `x` need not be injective. -/
theorem greedy_thin (hr : 0 ≤ r) (F : Finset ι) {M : ℝ}
    (bound : ∀ o : X, ((F.filter fun i => dist (x i) o ≤ r).card : ℝ) ≤ M) :
    ∃ T ⊆ F, (T : Set ι).Pairwise (fun i j => r < dist (x i) (x j)) ∧ (F.card : ℝ) ≤ T.card * M := by
  obtain ⟨T, sub, sep, cover⟩ := greedy_net x hr F
  let N (j : ι) := F.filter fun i => dist (x i) (x j) ≤ r
  have pays : F ⊆ T.biUnion N := by
    intro i hi
    obtain ⟨j, hj, hd⟩ := cover i hi
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hi, hd⟩⟩
  refine ⟨T, sub, sep, ?_⟩
  calc
    _ ≤ ∑ j ∈ T, ((N j).card : ℝ) := by exact_mod_cast (card_le_card pays).trans card_biUnion_le
    _ ≤ ∑ _j ∈ T, M := sum_le_sum fun j _ => bound (x j)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end E101.RankHarvest
