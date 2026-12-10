import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Finite error budgets for macro inputs and frame choices

The missing-pair density must be chosen *before* the near-extremal graph and
its trim.  A fixed tiny deficit suffices: there is no hypothesis that the
missing-pair count is already little-o along the chosen sequence of trims.
-/

namespace Erdos713.WireTrialBudget
open Filter
open scoped Topology

/-- Uniformly convert the normalized two-stage macro bound into any requested
fixed input tolerance.  `μ` separately controls the allowed missing density. -/
theorem input_tol {C τ μ : ℝ} (hC : 0 ≤ C) (K : ℝ) (hτ : 0 < τ) (hμ : 0 < μ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ μ ∧ ∀ᶠ q : ℕ in atTop,
      ∀ (h b : ℝ), h ≤ δ * (q : ℝ)^4 →
      b / (q : ℝ)^11 ≤ C*(h / (q : ℝ)^4 + 1/(q : ℝ)) +
        (K+1)*(C/(q : ℝ))^(1/4:ℝ) → b < τ * (q : ℝ)^11 := by
  let δ := min μ (τ/(2*(C+1)))
  have δ0 : 0 < δ := lt_min hμ (by positivity)
  refine ⟨δ,δ0,min_le_left ..,?_⟩
  have hmul := (le_div_iff₀ (by positivity : (0:ℝ) < 2*(C+1))).mp (min_le_right μ (τ/(2*(C+1))))
  change δ * _ ≤ τ at hmul
  have hδ : C*δ ≤ τ/2 := by nlinarith only [hmul,δ0]
  have hinfty := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 := hinfty.const_div_atTop C
  have h2 := (h1.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/4)).const_mul (K+1)
  have hlim : Tendsto (fun q : ℕ => C/(q:ℝ) + (K+1)*(C/(q:ℝ))^(1/4:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using h1.add h2
  filter_upwards [hlim.eventually_lt_const (half_pos hτ),eventually_ge_atTop (1:ℕ)] with q e hq
  change C/_ + _ < τ/2 at e
  have q0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  intro h b hmiss hbad
  have hh := (div_le_iff₀ (pow_pos q0 4)).mpr hmiss
  apply (div_lt_iff₀ (pow_pos q0 11)).mp
  have hmiss' := mul_le_mul_of_nonneg_left hh hC
  rw [mul_add,one_div,← div_eq_mul_inv] at hbad
  nlinarith only [hbad,hmiss',e,hδ]

/-- Pass a tolerance and initial order cutoff back through the macro estimate.
The two incidences may be trimmed asymmetrically. `h` may count only distinct
missing pairs while `mp, ml` include all missing pairs, so only their sum
needs to dominate `h`. Output caps use the caller's *original* tolerance `τ`.
This is the scalar adapter between a fixed-tolerance trial selection and
an arbitrary-tolerance near-trim. -/
theorem prior_choice {C τ : ℝ} (hC : 0 ≤ C) (K : ℝ) (hτ : 0 < τ) (N₀ : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ τ ∧ ∃ N : ℕ, N₀ ≤ N ∧ ∀ q : ℕ, N ≤ q →
    ∀ (mp ml h b : ℕ), h ≤ mp+ml → (mp:ℝ) + ml ≤ δ*(q:ℝ)^4 →
      (b:ℝ)/(q:ℝ)^11 ≤ C*((h:ℝ)/(q:ℝ)^4 + 1/(q:ℝ)) +
        (K+1)*(C/(q:ℝ))^(1/4:ℝ) →
      1 ≤ q ∧ (mp:ℝ) ≤ τ*(q:ℝ)^4 ∧ (ml:ℝ) ≤ τ*(q:ℝ)^4 ∧
        (b:ℝ) ≤ τ*(q:ℝ)^11 := by
  obtain ⟨δ,δ0,hδ,hN⟩ := input_tol hC K hτ hτ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hN.and (eventually_ge_atTop (1:ℕ)))
  refine ⟨δ,δ0,hδ,max N₀ N,le_max_left ..,?_⟩
  intro q hq mp ml h b hh hm hb
  have hh' : (h:ℝ) ≤ (mp:ℝ) + ml := by exact_mod_cast hh
  have cap := hm.trans (mul_le_mul_of_nonneg_right hδ (by positivity))
  obtain ⟨hz,q1⟩ := hN q ((le_max_right ..).trans hq)
  exact ⟨q1,(le_add_of_nonneg_right (Nat.cast_nonneg _)).trans cap,
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans cap,(hz _ _ (hh'.trans hm) hb).le⟩

end Erdos713.WireTrialBudget
