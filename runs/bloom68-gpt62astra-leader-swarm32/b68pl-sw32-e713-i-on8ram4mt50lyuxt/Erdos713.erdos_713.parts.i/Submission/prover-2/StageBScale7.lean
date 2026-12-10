import Submission.PacketScales7

/-! # Numerical interface to the oriented rich-anchor core

The large-in-`b` condition uses only the uniform maximum-degree multiplier
and the tolerated edge loss `ε`. All order cutoffs may then depend on the
asymptotic coefficient `c` and the exponent `p+1` of the assumed law. -/

open Filter
namespace Erdos713.PacketGrowth

noncomputable abbrev degMin (ε c p : ℝ) (n : ℕ) := ⌊ε*c*(n:ℝ)^p/32⌋₊
noncomputable abbrev degCap (U : ℕ) (c p : ℝ) (n : ℕ) := ⌈(U:ℝ)*c*(n:ℝ)^p⌉₊

/-- Once `b` is sufficiently large, the binary lower coefficient supplies the
critical-exponent budget for `EndpointFromCore31`. -/
theorem eventual_coefficients (U : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ c p : ℝ, 0 < c → (p = 1/2 → Real.sqrt (b:ℝ) ≤ 2*c) →
     p = 1/2 → 8*(2*(U:ℝ)*c) ≤ (ε*c/64)^3 := by
  filter_upwards [eventually_binary_critical (A:=ε/64) (C:=2*(U:ℝ)) (by positivity)] with b hb
  intro c p hc hbnd hp
  convert! hb c hc.le (hbnd hp) using 1; ring

theorem degMin_tendsto {ε c p : ℝ} (hε : 0 < ε) (hc : 0 < c) (hp : 0 < p) :
    Tendsto (degMin ε c p) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  have ht : ∀ᶠ n : ℕ in atTop, (M:ℝ) ≤ (ε*c/32)*(n:ℝ)^p := by
    simpa using eventually_rpow_scale_le (K:=(M:ℝ)) hp (show 0 < ε*c/32 by positivity)
  filter_upwards [ht] with n hn
  exact Nat.le_floor (by linarith only [hn])

/-- Degree scales, with the exact integer error needed by the oriented core
lemma. The last clause turns the numerical edge mass into its integer
precondition, without a cast argument downstream. -/
theorem eventual_degree_scales (U : ℕ) (hU : 1 ≤ U) {ε c p : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hc : 0 < c) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop,
      let d := degMin ε c p n
      let D := degCap U c p n
      1 ≤ d ∧ d ≤ D ∧ (ε*c/64)*(n:ℝ)^p ≤ (d:ℝ) ∧
      ((U:ℝ)*c*(n:ℝ)^p ≤ (D:ℝ)) ∧ (D:ℝ) ≤ (2*(U:ℝ)*c)*(n:ℝ)^p ∧
      (8*(d*n):ℕ) ≤ ε*(c*(n:ℝ)^(p+1))/2 ∧
      ∀ m : ℕ, ε*(c*(n:ℝ)^(p+1))/2 ≤ (m:ℝ) → 8*(d*n) ≤ m := by
  have hUp : 0 < (U:ℝ) := by exact_mod_cast (show 0 < U from hU)
  have hU1 : 1 ≤ (U:ℝ) := by exact_mod_cast hU
  have hsm := eventually_round_scale (A:=ε*c/32) (by positivity) hp
  have hlg := eventually_round_scale (A:=(U:ℝ)*c) (by positivity) hp
  have hmin := (degMin_tendsto hε hc hp).eventually_ge_atTop 1
  filter_upwards [hsm,hlg,hmin,eventually_ge_atTop (1:ℕ)] with n hfloor hceil h1 hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  let z : ℝ := (n:ℝ)^p
  have hz : 0 < z := Real.rpow_pos_of_pos hn' _
  have hdz : (degMin ε c p n:ℝ) ≤ ε*c*z/32 := Nat.floor_le (by positivity)
  have hDz : (U:ℝ)*c*z ≤ (degCap U c p n:ℝ) := Nat.le_ceil _
  have hcut : 8*(((degMin ε c p n)*n:ℕ):ℝ) ≤ ε*(c*(n:ℝ)^(p+1))/2 := by
    rw [Real.rpow_add hn', Real.rpow_one]
    push_cast
    have h := mul_le_mul_of_nonneg_right hdz hn'.le
    change _ ≤ ε*(c*(z * (n:ℝ)))/2
    nlinarith [show 0 ≤ ε*c*z*n by positivity]
  refine ⟨h1,?_,?_,hDz,?_,?_,?_⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    apply (hdz.trans ?_).trans hDz
    have hmul := mul_le_mul_of_nonneg_right (hε'.trans hU1) (mul_nonneg hc.le hz.le)
    nlinarith
  · convert! hfloor.1 using 1 <;> (try dsimp [degMin]) <;> ring_nf
  · convert! hceil.2 using 1 <;> ring_nf
  · exact_mod_cast hcut
  · intro m h
    exact_mod_cast hcut.trans h

end Erdos713.PacketGrowth
