import FormalConjecturesUtil

/-!
# Exact asymptotic criteria for strict three-sum extremal problems

These analytic lemmas do not assume either target theorem in `Submission.Spec`.
In particular, a counterexample requires a fixed cubic gain along an unbounded
sequence; a finite gain or a big-Theta estimate does not suffice.
-/

open Filter
open scoped Asymptotics Topology

namespace B3Asymptotic

/-- The cube-root asymptotic is exactly convergence of the cubic density to one. -/
theorem isEquivalent_cubeRoot_iff (a : ℕ → ℕ) :
    ((fun N ↦ (a N : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      Tendsto (fun N ↦ (a N : ℝ) ^ 3 / (N : ℝ)) atTop (𝓝 1) := by
  have hN : ∀ᶠ N : ℕ in atTop, (N : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact_mod_cast (by omega : N ≠ 0)
  have hroot (N : ℕ) : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = N := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
        (by decide : (3 : ℕ) ≠ 0)
  constructor
  · intro h
    have hc : (fun N ↦ (a N : ℝ) ^ 3) ~[atTop] (fun N ↦ (N : ℝ)) :=
      (h.pow 3).congr_right (Eventually.of_forall hroot)
    exact (Asymptotics.isEquivalent_iff_tendsto_one hN).mp hc
  · intro h
    have hc : (fun N ↦ (a N : ℝ) ^ 3) ~[atTop] (fun N ↦ (N : ℝ)) :=
      (Asymptotics.isEquivalent_iff_tendsto_one hN).mpr h
    have hr := hc.rpow (fun N ↦ Nat.cast_nonneg N) (r := (1 : ℝ) / 3)
    apply hr.congr_left
    filter_upwards [] with N
    change ((a N : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = (a N : ℝ)
    simpa only [one_div, Nat.cast_ofNat] using
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg (a N) : (0 : ℝ) ≤ a N)
        (by decide : (3 : ℕ) ≠ 0)

/-- A fixed cubic gain on arbitrarily large inputs disproves the asymptotic. -/
theorem not_isEquivalent_of_frequently_cube_ge (a : ℕ → ℕ)
    (ε : ℝ) (hε : 0 < ε)
    (hlarge : ∃ᶠ N : ℕ in atTop, (1 + ε) * (N : ℝ) ≤ (a N : ℝ) ^ 3) :
    ¬ (fun N ↦ (a N : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  intro h
  have ht := (isEquivalent_cubeRoot_iff a).mp h
  have hratio : ∃ᶠ N : ℕ in atTop, 1 + ε ≤ (a N : ℝ) ^ 3 / (N : ℝ) := by
    apply (hlarge.and_eventually (eventually_ge_atTop (1 : ℕ))).mono
    rintro N ⟨hc, hN⟩
    have hpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact (le_div_iff₀ hpos).mpr hc
  have := ge_of_tendsto_of_frequently ht hratio
  linarith

/-- A fixed cubic deficit on arbitrarily large inputs also disproves the asymptotic. -/
theorem not_isEquivalent_of_frequently_cube_le (a : ℕ → ℕ)
    (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∃ᶠ N : ℕ in atTop, (a N : ℝ) ^ 3 ≤ (1 - ε) * (N : ℝ)) :
    ¬ (fun N ↦ (a N : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  intro h
  have ht := (isEquivalent_cubeRoot_iff a).mp h
  have hratio : ∃ᶠ N : ℕ in atTop, (a N : ℝ) ^ 3 / (N : ℝ) ≤ 1 - ε := by
    apply (hsmall.and_eventually (eventually_ge_atTop (1 : ℕ))).mono
    rintro N ⟨hc, hN⟩
    have hpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact (div_le_iff₀ hpos).mpr hc
  have := le_of_tendsto_of_frequently ht hratio
  linarith

/-- Matching eventual cubic bounds, with every positive error, prove the asymptotic. -/
theorem isEquivalent_of_cube_bounds (a : ℕ → ℕ)
    (hbounds : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ≤ (a N : ℝ) ^ 3 ∧
        (a N : ℝ) ^ 3 ≤ (1 + ε) * (N : ℝ)) :
    (fun N ↦ (a N : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  apply (isEquivalent_cubeRoot_iff a).mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hbounds (ε / 2) (by positivity),
    eventually_ge_atTop (1 : ℕ)] with N hb hN
  have hpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlo := (le_div_iff₀ hpos).mpr hb.1
  have hhi := (div_le_iff₀ hpos).mpr hb.2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end B3Asymptotic
