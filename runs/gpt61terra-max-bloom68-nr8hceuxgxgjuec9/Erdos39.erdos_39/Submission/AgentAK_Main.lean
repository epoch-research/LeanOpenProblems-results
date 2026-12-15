import Submission.AgentAK_Summability

/-!
# An unconditional all-scale Sidon set beyond exponent `1/3`

The main theorem uses a single real-log slope.  The collision bound is
proved in `AgentAK_Summability`; it is not an extra hypothesis.
-/

open Filter MeasureTheory Asymptotics
open scoped ENNReal

namespace AgentAK

/-- Almost every slope has only finitely many bad conflict stages. -/
theorem ae_realLog_eventually_small_conflicts :
    ∀ᵐ α ∂slopeMeasure, ∀ᶠ i : ℕ in atTop,
      2 * (AgentP.conflictPairs (realLogTower α) i).card ≤ (realLogTower α i).card :=
  ae_eventually_small_conflicts_of_first_moment slopeMeasure realLogTower realLogProofStart
    (by intro α i hi; exact realLogProofStart_spec i hi α)
    (by intro n; exact aemeasurable_towerConflictCount _)
    realLog_first_moment_summable

/-- For almost every single common slope, the resulting *one* infinite
Sidon set satisfies an exact all-cutoff cubic/eighth-power inequality. -/
theorem ae_realLog_cubic_eighths :
    ∀ᵐ α ∂slopeMeasure,
      (realLogDeletedSet α).Infinite ∧ IsSidon (realLogDeletedSet α) ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        N^3 ≤ (Set.Icc 1 N ∩ realLogDeletedSet α).ncard^8 := by
  filter_upwards [ae_realLog_eventually_small_conflicts] with α hgood
  obtain ⟨k, hk⟩ := eventually_atTop.mp hgood
  let start := max realLogProofStart k
  have hh := deletedUnion_threeEighths (realLogTower α) start
    (realLogTower_sidon_stages α) (realLogTower_categories α)
    (realLogTower_bound α)
    (by intro i hi; exact realLogProofStart_spec i ((le_max_left _ _).trans hi) α)
    (by intro i hi; exact hk i ((le_max_right _ _).trans hi))
  exact ⟨hh.1, hh.2.1, threeEighthsCutoff (max start 50), hh.2.2⟩

/-- Unconditional explicit all-scale power bound, with a single Sidon set. -/
theorem exists_sidon_cubic_eighths :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        N^3 ≤ (Set.Icc 1 N ∩ A).ncard^8 := by
  obtain ⟨α, hα⟩ := ae_realLog_cubic_eighths.exists
  exact ⟨realLogDeletedSet α, hα⟩

/-- Unconditional `3/8` density in the same Big-O notation as the target. -/
theorem exists_sidon_threeEighths :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      (fun N : ℕ => (N : ℝ)^((3 : ℝ)/8)) =O[atTop]
        (fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) := by
  obtain ⟨A, hinf, hsid, N₀, hpow⟩ := exists_sidon_cubic_eighths
  exact ⟨A, hinf, hsid, cubic_eighths_to_bigO A N₀ hpow⟩

#print axioms ae_realLog_eventually_small_conflicts
#print axioms ae_realLog_cubic_eighths
#print axioms exists_sidon_cubic_eighths
#print axioms exists_sidon_threeEighths

end AgentAK
