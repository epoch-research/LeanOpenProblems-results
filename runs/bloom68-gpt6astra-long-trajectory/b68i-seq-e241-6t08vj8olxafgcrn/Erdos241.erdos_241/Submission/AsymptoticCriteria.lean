import FormalConjecturesUtil

/-!
# Cubic density and asymptotic equivalence

A sequence asymptotic to the real cube root of its index has cubic density
converging to one. Consequently a fixed cubic density greater than one at
unbounded indices would be a genuine counterexample, unlike isolated finite
examples or improvements that vanish in the limit.
-/

open Filter
open scoped Asymptotics Topology

namespace B3Packing

/-- Cubing an asymptotic cube-root estimate yields convergence of cubic density. -/
theorem cubic_density_tendsto {u : ℕ → ℝ}
    (h : u ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) :
    Tendsto (fun N ↦ u N ^ 3 / (N : ℝ)) atTop (𝓝 1) := by
  have hroot (N : ℕ) : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
    simpa only [one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
      (x := (N : ℝ)) (n := 3) (by positivity) (by decide)
  have hcube : (fun N ↦ u N ^ 3) ~[atTop] (fun N ↦ (N : ℝ)) := by
    simpa only [Pi.pow_def, hroot] using h.pow 3
  exact (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact_mod_cast (Nat.ne_of_gt hN))).mp hcube

/-- A fixed cubic-density improvement at unbounded indices rules out asymptotic
 equivalence to the cube root. -/
theorem not_equivalent_of_frequent_cubic_lower {u : ℕ → ℝ} {c : ℝ}
    (hc : 1 < c) (hlarge : ∃ᶠ N : ℕ in atTop, c * (N : ℝ) ≤ u N ^ 3) :
    ¬ u ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  intro heq
  have hlim := cubic_density_tendsto heq
  have hfreq : ∃ᶠ N : ℕ in atTop, c ≤ u N ^ 3 / (N : ℝ) := by
    apply (hlarge.and_eventually (eventually_gt_atTop (0 : ℕ))).mono
    rintro N ⟨hN, hpos⟩
    exact (le_div_iff₀ (by exact_mod_cast hpos)).mpr hN
  exact (not_le_of_gt hc) (ge_of_tendsto_of_frequently hlim hfreq)

end B3Packing
