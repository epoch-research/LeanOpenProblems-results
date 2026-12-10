import FormalConjecturesUtil

/-! The cumulative finite sets of centers and a bound on their sizes. -/

namespace E74

variable {V : Type*}

/-- Union of a finite sequence of center sets up to the current scale. -/
noncomputable def prefixCenters (T : ℕ → Finset V) (i : ℕ) : Finset V := by
  classical exact (Finset.range (i + 1)).biUnion T

theorem mem_prefixCenters_iff (T : ℕ → Finset V) {i : ℕ} {v : V} :
    v ∈ prefixCenters T i ↔ ∃ j ≤ i, v ∈ T j := by
  classical simp [prefixCenters]

theorem prefixCenters_card (T : ℕ → Finset V) (hT : ∀ j, (T j).card ≤ 2*j) (i : ℕ) :
    (prefixCenters T i).card ≤ 2*(i+1)^2 := by
  classical
  calc
    (prefixCenters T i).card ≤ ∑ j ∈ Finset.range (i+1), (T j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (i+1), 2*i := Finset.sum_le_sum fun j hj => (hT j).trans <|
      Nat.mul_le_mul_left _ (by simpa [Nat.lt_succ_iff] using hj)
    _ ≤ 2*(i+1)^2 := by simp; nlinarith [Nat.zero_le i]

theorem subset_prefixCenters (T : ℕ → Finset V) {j i : ℕ} (hji : j ≤ i) :
    T j ⊆ prefixCenters T i := fun _ hv => (mem_prefixCenters_iff T).mpr ⟨j, hji, hv⟩

theorem prefixCenters_mono (T : ℕ → Finset V) : Monotone (prefixCenters T) := by
  intro i j hij v hv
  obtain ⟨k, hk, hv⟩ := (mem_prefixCenters_iff T).mp hv
  exact subset_prefixCenters T (hk.trans hij) hv

end E74
