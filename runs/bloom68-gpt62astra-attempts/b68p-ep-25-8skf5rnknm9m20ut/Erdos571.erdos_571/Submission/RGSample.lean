import Submission.Contracts

/-! A deterministic fixed-cardinality version of sampling with uniform marginals. -/
namespace E571.RG
open Finset
variable {V : Type*}

/-- Some `k`-subset has at least its proportional share of the total weight. Delete a
minimum-weight point at each step, so the mean never goes down. -/
theorem weighted_sample (S : Finset V) (w : V → ℕ) (k : ℕ) (hk : k ≤ S.card) :
    ∃ T ⊆ S, T.card = k ∧ k * (∑ v ∈ S, w v) ≤ S.card * ∑ v ∈ T, w v := by
  classical
  by_cases hk0 : k = 0
  · exact ⟨∅, empty_subset _, by simp [hk0], by simp [hk0]⟩
  by_cases heq : k = S.card
  · exact ⟨S, Subset.rfl, heq.symm, heq ▸ le_rfl⟩
  obtain ⟨a,ha,hmin⟩ := S.exists_min_image w (card_pos.mp (by omega))
  have hc := card_erase_add_one ha
  have hs := S.sum_erase_add w ha
  have avg : S.card * w a ≤ ∑ v ∈ S, w v := by
    simpa using sum_le_sum hmin
  have inc : (S.erase a).card * (∑ v ∈ S, w v) ≤ S.card * ∑ v ∈ S.erase a, w v := by
    rw [← hc, ← hs] at avg ⊢
    nlinarith only [avg]
  obtain ⟨T,hT,ck,hm⟩ := weighted_sample (S.erase a) w k (by omega)
  refine ⟨T,hT.trans (erase_subset ..),ck,?_⟩
  apply Nat.le_of_mul_le_mul_left (c := (S.erase a).card) _ (by omega)
  calc
    _ = k * ((S.erase a).card * ∑ v ∈ S, w v) := by ring
    _ ≤ k * (S.card * ∑ v ∈ S.erase a, w v) := Nat.mul_le_mul_left _ inc
    _ = S.card * (k * ∑ v ∈ S.erase a, w v) := by ring
    _ ≤ S.card * ((S.erase a).card * ∑ v ∈ T, w v) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring
termination_by S.card
decreasing_by omega

end E571.RG
