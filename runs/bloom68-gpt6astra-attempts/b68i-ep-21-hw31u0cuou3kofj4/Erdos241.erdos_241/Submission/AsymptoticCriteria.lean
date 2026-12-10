import FormalConjecturesUtil

/-!
# Cubic asymptotic criteria

Analytic reductions for nonnegative integer-valued extremal functions. These
results are independent of both placeholders in `Submission.Spec`.
-/

namespace CubicAsymptotics

open Filter
open scoped Topology Asymptotics

/-- Cubing removes the real cube-root denominator without an exceptional case. -/
theorem cube_ratio (g : ℕ → ℕ) (N : ℕ) :
    ((g N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (g N : ℝ) ^ 3 / (N : ℝ) := by
  rw [div_pow]
  congr 1
  simpa only [one_div, Nat.cast_ofNat] using
    (Real.rpow_inv_natCast_pow (x := (N : ℝ)) (n := 3) (by positivity) (by decide))

/-- The conjectured cube-root equivalence is exactly convergence of the cubed ratio. -/
theorem equivalent_cuberoot_iff (g : ℕ → ℕ) :
    ((fun N : ℕ => (g N : ℝ)) ~[atTop]
      (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    Tendsto (fun N : ℕ => (g N : ℝ) ^ 3 / (N : ℝ)) atTop (𝓝 1) := by
  have hnonzero : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _)
  rw [Asymptotics.isEquivalent_iff_tendsto_one hnonzero]
  constructor
  · intro h
    have hc := h.pow 3
    simpa only [Pi.div_apply, one_pow, cube_ratio] using hc
  · intro h
    have hc := (Real.continuous_rpow_const (q := (3 : ℝ)⁻¹) (by positivity)).tendsto 1
    have ht := hc.comp h
    have heq : (fun N : ℕ => ((g N : ℝ) ^ 3 / (N : ℝ)) ^ (3 : ℝ)⁻¹) =
        (fun N : ℕ => (g N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) := by
      funext N
      rw [← cube_ratio]
      exact Real.pow_rpow_inv_natCast (by positivity) (by decide : (3 : ℕ) ≠ 0)
    simpa only [Function.comp_def, Real.one_rpow, heq, Pi.div_def] using ht

/-- A uniform positive excess of the cubed ratio on an unbounded family refutes
cube-root asymptotic equivalence. -/
theorem not_equivalent_of_frequently_large (g : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε)
    (hlarge : ∃ᶠ N : ℕ in atTop, 1 + ε ≤ (g N : ℝ) ^ 3 / (N : ℝ)) :
    ¬ ((fun N : ℕ => (g N : ℝ)) ~[atTop]
      (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3))) := by
  intro h
  have hlim := (equivalent_cuberoot_iff g).mp h
  have hlt := hlim.eventually_lt_const (show (1 : ℝ) < 1 + ε by linarith)
  have hfalse := hlarge.and_eventually hlt
  obtain ⟨N, hN⟩ := hfalse.exists
  exact not_lt_of_ge hN.1 hN.2

end CubicAsymptotics
