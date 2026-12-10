import FormalConjecturesUtil

/-! # Exceptional endpoints through stage `i` -/
namespace Erdos74.Disproof
variable {V : Type*}

noncomputable def endCenters (E : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset V := by
  classical
  exact (Finset.range (i+1)).biUnion fun j ↦ (E j).biUnion Sym2.toFinset

theorem mem_endCenters {E : ℕ → Finset (Sym2 V)} {i j : ℕ} (h : j ≤ i)
    {e : Sym2 V} (he : e ∈ E j) {v : V} (hv : v ∈ e) : v ∈ endCenters E i := by
  classical
  simp only [endCenters, Finset.mem_biUnion, Finset.mem_range, Sym2.mem_toFinset]
  exact ⟨j, by omega, e, he, hv⟩

theorem endCenters_mono (E : ℕ → Finset (Sym2 V)) : Monotone (endCenters E) := by
  classical
  intro i j hij v hv
  simp only [endCenters, Finset.mem_biUnion, Finset.mem_range] at hv ⊢
  obtain ⟨k, hk, he⟩ := hv
  exact ⟨k, by omega, he⟩

theorem card_endCenters_le (E : ℕ → Finset (Sym2 V)) (hc : ∀ i, (E i).card ≤ i)
    (i : ℕ) : (endCenters E i).card ≤ (i+1) * (i*2) := by
  classical
  unfold endCenters
  refine le_trans ?_ (b := (Finset.range (i+1)).card * (i*2)) (by simp)
  refine Finset.card_biUnion_le_card_mul (Finset.range (i+1)) (fun j ↦ (E j).biUnion Sym2.toFinset) (i*2) fun j hj ↦ ?_
  calc
    _ ≤ (E j).card * 2 := Finset.card_biUnion_le_card_mul (E j) Sym2.toFinset 2 fun e _ ↦ by
      rw [Sym2.card_toFinset]; split <;> omega
    _ ≤ i*2 := by
      have hj' : j < i+1 := Finset.mem_range.mp hj
      have := hc j
      omega

theorem endCenters_zero (E : ℕ → Finset (Sym2 V)) (hc : ∀ i, (E i).card ≤ i) :
    endCenters E 0 = ∅ := by
  classical
  have h := card_endCenters_le E hc 0
  simpa using h

end Erdos74.Disproof
