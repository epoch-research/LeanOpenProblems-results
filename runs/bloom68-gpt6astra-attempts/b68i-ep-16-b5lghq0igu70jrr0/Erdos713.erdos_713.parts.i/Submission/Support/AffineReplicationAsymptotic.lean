import Mathlib

/-!
# Linear asymptotics from approximately optimal repeatable blocks

An affine lower bound contributes its slope to the limiting lower density.
If such slopes approximate every large-index density, the ratio converges.
-/

namespace Erdos713

open Filter
open scoped Topology

/-- Every affine lower bound gives a lower bound for the limiting lower ratio. -/
theorem affine_lower_le_liminf (a : ℕ → ℝ)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => a n / (n : ℝ)))
    {r b : ℝ} (h : ∀ n : ℕ, r * (n : ℝ) - b ≤ a n) :
    r ≤ liminf (fun n : ℕ => a n / (n : ℝ)) atTop := by
  have hlim : Tendsto (fun n : ℕ => r - b / (n : ℝ)) atTop (𝓝 r) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat b)
  have hineq : ∀ᶠ n : ℕ in atTop, r - b / (n : ℝ) ≤ a n / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    calc
      r - b / (n : ℝ) = (r * (n : ℝ) - b) / (n : ℝ) := by field_simp
      _ ≤ a n / (n : ℝ) := div_le_div_of_nonneg_right (h n) (Nat.cast_nonneg n)
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf hineq hlim.isBoundedUnder_ge hbdd.isCoboundedUnder_ge

/-- If approximately optimal finite densities can always be repeated, up to an
affine boundary cost, an eventual linear upper bound forces convergence. -/
theorem exists_ratio_limit_of_affine_replication (a : ℕ → ℝ)
    (hnonneg : ∀ n, 0 ≤ a n) {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, a n ≤ C * (n : ℝ))
    (hrep : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      ∃ r b : ℝ, a n ≤ r * (n : ℝ) + ε * (n : ℝ) + B ∧
        ∀ m : ℕ, r * (m : ℝ) - b ≤ a m) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ C ∧
      Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 c) := by
  let u : ℕ → ℝ := fun n => a n / (n : ℝ)
  have hupper : ∀ᶠ n in atTop, u n ≤ C := by
    filter_upwards [hC, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    exact (div_le_iff₀ (Nat.cast_pos.mpr hnpos)).mpr hn
  have hbdd : IsBoundedUnder (· ≤ ·) atTop u := ⟨C, hupper⟩
  have hzero : ∀ n, 0 ≤ u n := fun n => div_nonneg (hnonneg n) (Nat.cast_nonneg n)
  have hzeroEv : ∀ᶠ n : ℕ in atTop, 0 ≤ u n := Eventually.of_forall hzero
  have hlower : IsBoundedUnder (· ≥ ·) atTop u := ⟨0, hzeroEv⟩
  let c := liminf u atTop
  have hc : 0 ≤ c := le_liminf_of_le hbdd.isCoboundedUnder_ge (Eventually.of_forall hzero)
  have hsup : limsup u atTop ≤ c := by
    apply (limsup_le_iff hlower.isCoboundedUnder_le hbdd).mpr
    intro y hy
    let ε := (y - c) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨B, hB⟩ := hrep ε hε
    have hsmall : ∀ᶠ n : ℕ in atTop, B / (n : ℝ) < ε :=
      (tendsto_const_div_atTop_nhds_zero_nat B).eventually (gt_mem_nhds hε)
    filter_upwards [hsmall, hB, eventually_gt_atTop (0 : ℕ)] with n hn hnB hnpos
    obtain ⟨r, b, han, hab⟩ := hnB
    have hrc : r ≤ c := affine_lower_le_liminf a hbdd hab
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hnpos).ne'
    calc
      u n ≤ (r * (n : ℝ) + ε * (n : ℝ) + B) / (n : ℝ) :=
        div_le_div_of_nonneg_right han (Nat.cast_nonneg n)
      _ = r + ε + B / (n : ℝ) := by field_simp
      _ ≤ c + ε + B / (n : ℝ) := by linarith
      _ < y := by dsimp [ε] at *; linarith
  have hlim : Tendsto u atTop (𝓝 c) :=
    tendsto_of_le_liminf_of_limsup_le le_rfl hsup hbdd hlower
  exact ⟨c, hc, le_of_tendsto hlim hupper, hlim⟩

end Erdos713
