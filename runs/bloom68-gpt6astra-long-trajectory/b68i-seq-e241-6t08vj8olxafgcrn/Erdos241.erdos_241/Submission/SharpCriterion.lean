import Submission.TauberianBoseChowla

/-!
# The unresolved sharp B₃ upper bound

The unconditional sharp lower bound makes the original asymptotic-equivalence
proposition equivalent to just its sharp upper bound. We also give the equivalent
uniform finite-set cubic bound and characterize failure by a fixed cubic density
greater than one at arbitrarily large interval sizes. These are criteria only:
neither the conjecture nor its negation is proved or assumed.
-/

open Filter Finset
open scoped Asymptotics Topology

namespace Erdos241

/-- Given the proved sharp lower bound, only the matching upper bound remains. -/
theorem f_three_asymptotic_iff_eventually_upper :
    ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        (f N 3 : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) ^ ((1 : ℝ) / 3) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  rw [Asymptotics.isEquivalent_iff_tendsto_one (hpos.mono fun _ hN ↦ ne_of_gt hN)]
  constructor
  · intro h ε hε
    filter_upwards [(tendsto_order.mp h).2 (1 + ε) (by linarith), hpos] with N hN hNpos
    exact ((div_lt_iff₀ hNpos).mp hN).le
  · intro hu
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have hε : 0 < (1 - a) / 2 := by linarith
      filter_upwards [eventually_f_three_lower hε, hpos] with N hN hNpos
      exact lt_of_lt_of_le (by linarith : a < 1 - (1 - a) / 2)
        ((le_div_iff₀ hNpos).mpr hN)
    · intro b hb
      have hε : 0 < (b - 1) / 2 := by linarith
      filter_upwards [hu _ hε, hpos] with N hN hNpos
      exact lt_of_le_of_lt ((div_le_iff₀ hNpos).mpr hN)
        (by linarith : 1 + (b - 1) / 2 < b)

/-- Cubic-density form of the remaining sharp upper bound. -/
theorem f_three_asymptotic_iff_eventually_cubic_upper :
    ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        (f N 3 : ℝ) ^ 3 ≤ (1 + ε) * (N : ℝ) := by
  constructor
  · intro h ε hε
    have hlim := B3Packing.cubic_density_tendsto h
    filter_upwards [(tendsto_order.mp hlim).2 (1 + ε) (by linarith),
      eventually_gt_atTop (0 : ℕ)] with N hN hNpos
    exact ((div_lt_iff₀ (show 0 < (N : ℝ) by exact_mod_cast hNpos)).mp hN).le
  · intro hu
    apply f_three_asymptotic_iff_eventually_upper.mpr
    intro ε hε
    filter_upwards [hu ε hε] with N hN
    have hroot : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
      simpa only [one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
        (x := (N : ℝ)) (n := 3) (by positivity) (by decide)
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [mul_pow, hroot]
    exact hN.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg ε, pow_pos hε 3] : 1 + ε ≤ (1 + ε) ^ 3)
      (Nat.cast_nonneg N))

/-- Equivalent uniform upper bound for every strong B₃ subset of `[1, N]`. -/
theorem f_three_asymptotic_iff_eventually_card_cubic_upper :
    ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
        A ⊆ Icc 1 N → B3Packing.StrongB3 A →
          (A.card : ℝ) ^ 3 ≤ (1 + ε) * (N : ℝ) := by
  rw [f_three_asymptotic_iff_eventually_cubic_upper]
  constructor
  · intro hu ε hε
    filter_upwards [hu ε hε] with N hN
    intro A hAN hA
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by
      exact_mod_cast card_le_f_three hAN hA) 3).trans hN
  · intro hu ε hε
    filter_upwards [hu ε hε] with N hN
    obtain ⟨A, hAN, hA, hcard⟩ := exists_maximizer_three N
    simpa only [hcard] using hN A hAN hA

/-- Failure is equivalent to a fixed cubic-density improvement along unbounded
interval sizes; no such family is asserted to exist. -/
theorem not_f_three_asymptotic_iff_dense_family :
    (¬ (fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      ∃ c : ℝ, 1 < c ∧ ∀ K : ℕ, ∃ N : ℕ, K ≤ N ∧ ∃ A : Finset ℕ,
        A ⊆ Icc 1 N ∧ B3Packing.StrongB3 A ∧ c * (N : ℝ) ≤ (A.card : ℝ) ^ 3 := by
  constructor
  · intro h
    rw [f_three_asymptotic_iff_eventually_cubic_upper] at h
    obtain ⟨ε, hε, hfreq⟩ : ∃ ε : ℝ, 0 < ε ∧
        ∃ᶠ N : ℕ in atTop, (1 + ε) * (N : ℝ) < (f N 3 : ℝ) ^ 3 := by
      simpa only [not_forall, exists_prop, Filter.not_eventually, not_le] using h
    refine ⟨1 + ε, by linarith, ?_⟩
    intro K
    obtain ⟨N, hKN, hN⟩ := Filter.frequently_atTop.mp hfreq K
    obtain ⟨A, hAN, hA, hcard⟩ := exists_maximizer_three N
    refine ⟨N, hKN, A, hAN, hA, ?_⟩
    simpa only [hcard] using hN.le
  · rintro ⟨c, hc, hfamily⟩
    apply B3Packing.not_equivalent_of_frequent_cubic_lower hc
    apply Filter.frequently_atTop.mpr
    intro K
    obtain ⟨N, hKN, A, hAN, hA, hlarge⟩ := hfamily K
    refine ⟨N, hKN, hlarge.trans ?_⟩
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by
      exact_mod_cast card_le_f_three hAN hA) 3

end Erdos241
