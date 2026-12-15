import Submission.Compactness

/-! Exact semantic characterizations, independently of the specification module. -/
open Set Filter AdditiveCombinatorics
open scoped Pointwise

namespace Erdos28LiteratureSemantics

theorem limsup_top_iff_unbounded_in_every_tail (A : Set ℕ) :
    Filter.limsup (fun n => (sumRep A n : ℕ∞)) Filter.atTop = (⊤ : ℕ∞) ↔
      ∀ K N : ℕ, ∃ n ≥ N, K < sumRep A n := by
  classical
  constructor
  · intro htop K N
    by_contra hn
    have htail : ∀ n, N ≤ n → sumRep A n ≤ K := by
      intro n hN
      by_contra hr
      exact hn ⟨n, hN, by omega⟩
    have hcap : ∀ n, sumRep A n ≤ max K N := by
      intro n
      by_cases hN : N ≤ n
      · exact (htail n hN).trans (le_max_left K N)
      · have hb := Erdos28Compactness.sumRep_le_succ A n
        omega
    exact ((Erdos28Compactness.limsup_ne_top_iff_global_cap A).2
      ⟨max K N, hcap⟩) htop
  · intro h
    by_contra htop
    obtain ⟨K, hcap⟩ := (Erdos28Compactness.limsup_ne_top_iff_global_cap A).1 htop
    obtain ⟨n, _, hn⟩ := h K 0
    exact (not_lt_of_ge (hcap n)) hn

/-- Cofiniteness of the pointwise sumset is exactly eventual positivity of
    the ordered representation function. -/
theorem cofinite_sumset_iff_eventual_pos (A : Set ℕ) :
    (A + A)ᶜ.Finite ↔ ∃ M, ∀ n ≥ M, 0 < sumRep A n := by
  classical
  constructor
  · intro h
    obtain ⟨M, hM⟩ := h.bddAbove
    refine ⟨M + 1, ?_⟩
    intro n hn
    apply (Erdos28Compactness.sumRep_pos_iff A n).mpr
    by_contra hnot
    have hb := hM (show n ∈ (A + A)ᶜ from hnot)
    omega
  · rintro ⟨M, hM⟩
    have hsub : (A + A)ᶜ ⊆ (Finset.range M : Set ℕ) := by
      intro n hn
      have hnlt : n < M := by
        by_contra hnot
        have hp := hM n (by omega)
        exact hn ((Erdos28Compactness.sumRep_pos_iff A n).mp hp)
      simpa using hnlt
    exact (Finset.finite_toSet _).subset hsub

theorem negated_basis_claim_iff_bounded_basis :
    ¬ (∀ A : Set ℕ, (A + A)ᶜ.Finite →
      Filter.limsup (fun n => (sumRep A n : ℕ∞)) Filter.atTop = (⊤ : ℕ∞)) ↔
    ∃ A : Set ℕ, (A + A)ᶜ.Finite ∧ ∃ K, ∀ n, sumRep A n ≤ K := by
  classical
  simp only [not_forall, Erdos28Compactness.limsup_ne_top_iff_global_cap, exists_prop]

#print axioms limsup_top_iff_unbounded_in_every_tail
#print axioms cofinite_sumset_iff_eventual_pos
#print axioms negated_basis_claim_iff_bounded_basis

end Erdos28LiteratureSemantics
