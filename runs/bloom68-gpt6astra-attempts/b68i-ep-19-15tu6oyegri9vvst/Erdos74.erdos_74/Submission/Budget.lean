import Submission.Transversal

/-!
A single divergent budget whose values stay below every prescribed certificate
threshold.  No estimate for the inverse function is needed.
-/

namespace Erdos74Proof

open Filter SimpleGraph

/-- A finite threshold for each deletion budget. -/
def threshold (i : ℕ) : ℕ := i + certificateBound (scale i) i

private theorem exists_threshold (n : ℕ) : ∃ i, n ≤ threshold i := by
  exact ⟨n, Nat.le_add_right _ _⟩

/-- The inverse of the certificate thresholds, chosen by least index. -/
noncomputable def slowBudget (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_threshold n)

theorem slowBudget_le {n i : ℕ} (hn : n ≤ certificateBound (scale i) i) :
    slowBudget n ≤ i := by
  classical
  apply Nat.find_min' (exists_threshold n)
  unfold threshold
  omega

theorem slowBudget_tendsto : Tendsto slowBudget atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro b
  refine eventually_atTop.2 ⟨(Finset.range b).sum threshold + 1, ?_⟩
  intro n hn
  by_contra h
  have hb : slowBudget n < b := by omega
  have hs : threshold (slowBudget n) ≤ (Finset.range b).sum threshold :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (threshold i)) (Finset.mem_range.mpr hb)
  have ht : n ≤ threshold (slowBudget n) := Nat.find_spec (exists_threshold n)
  omega

/-- The hereditary slow budget gives global transversals at all scales. -/
theorem deletions_of_slowBudget {V : Type*} (G : SimpleGraph V)
    (h : ∀ S : Finset V, Repairable G S (slowBudget S.card)) :
    ∀ i : ℕ, ∃ D : Finset (Sym2 V), D.card ≤ i ∧
      ShortOddFree (G.deleteEdges (D : Set (Sym2 V))) (scale i) := by
  intro i
  apply exists_shortOddFree_deletion G (scale i) i
  intro S hS
  obtain ⟨D, hD, hc⟩ := h S
  exact ⟨D, hD.trans (slowBudget_le hS), hc⟩

end Erdos74Proof
