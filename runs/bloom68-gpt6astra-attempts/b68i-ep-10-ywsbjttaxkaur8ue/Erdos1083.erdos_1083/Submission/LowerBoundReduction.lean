import Submission.AsymptoticReduction
import Submission.GridUpperBound

/-!
# Reduction to the lower bound

The grid construction proves the upper half of the desired exponent. Consequently
only the following lower-bound condition remains. These are equivalences, not an
assertion that the lower-bound condition holds.
-/

open Filter Asymptotics

namespace Erdos1083

/-- The exponent statement for one dimension is equivalent to its lower half. -/
theorem asymptotic_iff_eventual_lower_bound {d : ℕ} (hd : 3 ≤ d) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) =
          (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) ≤
        (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ)) := by
  rw [AsymptoticReduction.euclidean_minimalDistinctDistances_asymptotic_iff_power_bounds hd]
  constructor
  · intro h ε hε
    exact (h ε hε).mono fun _ hn => hn.1
  · intro h ε hε
    exact (h ε hε).and
      (GridUpperBound.minimalDistinctDistances_eventually_le_rpow (by omega) ε hε)

/-- A lower bound on the minimum is exactly a uniform bound over finite configurations. -/
theorem le_minimalDistinctDistances_iff {X : Type*} [MetricSpace X] [Infinite X]
    (n : ℕ) (b : ℝ) :
    b ≤ (minimalDistinctDistances X n : ℝ) ↔
      ∀ s : Finset X, s.card = n → b ≤ (distinctDistances s : ℝ) := by
  constructor
  · intro h s hs
    exact h.trans (Nat.cast_le.mpr (GridUpperBound.minimalDistinctDistances_le s hs))
  · intro h
    have hne : {m : ℕ | ∃ s : Finset X,
        s.card = n ∧ distinctDistances s = m}.Nonempty := by
      obtain ⟨s, hs⟩ := Finset.exists_card_eq (α := X) n
      exact ⟨distinctDistances s, s, hs, rfl⟩
    obtain ⟨s, hs, hm⟩ : ∃ s : Finset X,
        s.card = n ∧ distinctDistances s = minimalDistinctDistances X n := Nat.sInf_mem hne
    simpa only [hm] using h s hs

/-- Fully geometric formulation of the exact remaining lower bound. -/
theorem asymptotic_iff_configuration_lower_bound {d : ℕ} (hd : 3 ≤ d) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) =
          (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n)) ↔
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s : Finset (EuclideanSpace ℝ (Fin d)),
      N ≤ s.card → (s.card : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) ≤
        (distinctDistances s : ℝ)) := by
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  rw [asymptotic_iff_eventual_lower_bound hd]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε)
    refine ⟨N, fun s hs => ?_⟩
    exact (le_minimalDistinctDistances_iff s.card _).mp (hN s.card hs) s rfl
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    apply (le_minimalDistinctDistances_iff n _).mpr
    intro s hs
    simpa only [hs] using hN s (by simpa only [hs] using hn)

end Erdos1083
