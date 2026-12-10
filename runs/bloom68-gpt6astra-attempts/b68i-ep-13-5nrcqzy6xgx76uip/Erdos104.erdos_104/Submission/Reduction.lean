import Submission.Counting

/-! Reduction of the asymptotic maximum to a uniform estimate for finite configurations. -/

open Filter

namespace Erdos104Aux

/-- The supremum dominates each count because the possible counts are bounded. -/
lemma count_le_maximum (P : Finset E) :
    (qualifying P).ncard ≤ sSup (counts P.card) :=
  le_csSup (counts_bddAbove P.card) ⟨P, rfl, rfl⟩

/-- The elementary pair count supplies a uniform quadratic bound for the maximum. -/
lemma maximum_le_quadratic (n : ℕ) :
    ((sSup (counts n) : ℕ) : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ) ^ 2 := by
  have h : ((sSup (counts n) : ℕ) : ℝ) * 3 ≤ (n.choose 2 : ℝ) * 2 := by
    exact_mod_cast maximum_mul_three_le n
  rw [Nat.cast_choose_two] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- The maximum is `O(n²)`; strengthening this to `o(n²)` is the remaining problem. -/
theorem maximum_isBigO :
    (fun n : ℕ => ((sSup (counts n) : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  apply Asymptotics.IsBigO.of_bound (1 / 3)
  exact Filter.Eventually.of_forall fun n => by
    simpa only [norm_pow, Real.norm_natCast] using maximum_le_quadratic n

/-- The desired little-o assertion is exactly a uniform bound on all sufficiently large
finite configurations. Maximum attainment handles the reverse implication. -/
theorem maximum_isLittleO_iff_uniform :
    ((fun n : ℕ => ((sSup (counts n) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset E, N ≤ P.card →
      ((qualifying P).ncard : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  constructor
  · intro h ε hε
    have hb := (Asymptotics.isLittleO_iff.mp h) hε
    simp only [norm_pow, Real.norm_natCast] at hb
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
    refine ⟨N, fun P hP => ?_⟩
    exact (Nat.cast_le.mpr (count_le_maximum P)).trans (hN P.card hP)
  · intro h
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    obtain ⟨P, hP, hmax⟩ := exists_maximizer n
    have hb := hN P (by simpa [hP] using hn)
    simpa [hP, hmax, norm_pow, Real.norm_natCast] using hb

/-- A quadratic lower bound on arbitrarily large configurations is exactly the obstruction
 to the uniform little-o estimate. -/
theorem not_maximum_isLittleO_iff :
    (¬ ((fun n : ℕ => ((sSup (counts n) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2))) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ P : Finset E, N ≤ P.card ∧
      ε * (P.card : ℝ) ^ 2 < ((qualifying P).ncard : ℝ) := by
  rw [maximum_isLittleO_iff_uniform]
  push Not
  rfl

end Erdos104Aux
