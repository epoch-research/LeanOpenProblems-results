import Submission.E713.Basis

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Grid peaks and dips for a pure power law

At the good orders `N = gridScale k`, the normalized lower bound is exactly
`√3 / 2 - (1 / 2) / √N`. A pure power law therefore cannot dip by a fixed
amount below `√3 / 2` at arbitrarily large orders, grid or otherwise.
-/

open Filter Topology

namespace Erdos713Partial

lemma tendsto_gridScale_atTop : Tendsto gridScale atTop atTop := by
  apply StrictMono.tendsto_atTop
  intro i j hij
  exact pow_lt_pow_right₀ (by decide : 1 < (3 : ℕ)) (by omega : 2*i+1 < 2*j+1)

private lemma gridScale_degree_eq (k : ℕ) :
    (3 : ℝ)^(k+1) = Real.sqrt 3 * Real.sqrt (gridScale k : ℝ) := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), gridScale, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_succ', show 2*k+1+1 = (k+1)*2 by omega, pow_mul, Real.sqrt_sq (by positivity)]

/-- Limit of the guaranteed lower bound, not necessarily of `f` itself on the grid. -/
theorem gridScale_lower_tendsto :
    Tendsto (fun k : ℕ ↦ ((gridScale k * (3^(k+1)-1) : ℕ) : ℝ) / 2 /
      (gridScale k : ℝ)^(3/2 : ℝ)) atTop (𝓝 (Real.sqrt 3 / 2)) := by
  have hs : Tendsto (fun k : ℕ ↦ Real.sqrt (gridScale k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_gridScale_atTop)
  have ht : Tendsto (fun k : ℕ ↦ Real.sqrt 3 / 2 - (1 / 2 : ℝ) / Real.sqrt (gridScale k : ℝ))
      atTop (𝓝 (Real.sqrt 3 / 2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := Real.sqrt 3 / 2)).sub
      (hs.const_div_atTop (1 / 2 : ℝ))
  apply ht.congr
  intro k
  have hx : 0 < (gridScale k : ℝ) := by unfold gridScale; positivity
  have hone : 1 ≤ (3 : ℕ)^(k+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.cast_mul, Nat.cast_sub hone, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
    gridScale_degree_eq k, show (3/2 : ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp [hx.ne', (Real.sqrt_pos.mpr hx).ne']

/-- Any finite limit at exponent `3/2` must dominate the grid peak. -/
theorem gridScale_peak_le_of_tendsto {f : ℕ → ℕ}
    (hp : ∀ k, gridScale k * (3^(k+1)-1) ≤ 2*f (gridScale k)) {c : ℝ}
    (ht : Tendsto (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)^(3/2 : ℝ)) atTop (𝓝 c)) :
    Real.sqrt 3 / 2 ≤ c := by
  apply le_of_tendsto_of_tendsto' gridScale_lower_tendsto (ht.comp tendsto_gridScale_atTop)
  intro k
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact_mod_cast (hp k).trans_eq (Nat.mul_comm 2 _)

private lemma change_exponent (f : ℕ → ℕ) (a d : ℝ) :
    (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)^a * (n : ℝ)^(a-d)) =ᶠ[atTop]
      (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)^d) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.rpow_sub hx]
  exact div_mul_div_cancel₀ (Real.rpow_pos_of_pos hx a).ne'

/-- A pure power law meeting the grid lower bounds stays above each strictly
subpeak coefficient at *all* sufficiently large orders. -/
theorem gridScale_forces_eventual {f : ℕ → ℕ}
    (hp : ∀ k, gridScale k * (3^(k+1)-1) ≤ 2*f (gridScale k))
    (h : PowerLaw f) {b : ℝ} (hb : b < Real.sqrt 3 / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, b < (f n : ℝ) / (n : ℝ)^(3/2 : ℝ) := by
  obtain ⟨a, c, _, hc, he⟩ := h
  have ht := (power_equiv_iff hc).mp he
  rcases lt_trichotomy a (3/2 : ℝ) with ha | rfl | ha
  · -- A smaller exponent would give limit zero even along the grid.
    have hz : Tendsto (fun n : ℕ ↦ (n : ℝ)^(a-3/2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_sub] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
    have hzero : Tendsto (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)^(3/2 : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (ht.mul hz).congr' (change_exponent f a (3/2))
    exact ((by positivity : (0 : ℝ) < Real.sqrt 3 / 2).not_ge
      (gridScale_peak_le_of_tendsto hp hzero)).elim
  · exact ht.eventually_const_lt (hb.trans_le (gridScale_peak_le_of_tendsto hp ht))
  · -- A larger exponent gives divergence at scale `3/2`, since `c > 0`.
    have hi : Tendsto (fun n : ℕ ↦ (n : ℝ)^(a-3/2)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
    exact ((ht.pos_mul_atTop hc hi).congr' (change_exponent f a (3/2))).eventually
      (eventually_gt_atTop b)

/-- Arbitrarily large dips by a fixed amount below the grid peak exclude a pure power law. -/
theorem gridScale_not_powerLaw_of_frequently_le {f : ℕ → ℕ}
    (hp : ∀ k, gridScale k * (3^(k+1)-1) ≤ 2*f (gridScale k)) {b : ℝ}
    (hb : b < Real.sqrt 3 / 2)
    (hdip : ∃ᶠ n : ℕ in atTop, (f n : ℝ) ≤ b * (n : ℝ)^(3/2 : ℝ)) : ¬ PowerLaw f := by
  intro h
  apply hdip
  filter_upwards [gridScale_forces_eventual hp h hb, eventually_gt_atTop (0 : ℕ)] with n hlt hn
  exact ((lt_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).mp hlt).not_ge


end Erdos713Partial
