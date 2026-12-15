import Submission.Pairing

/-!
# Reduction to the middle divisors in degrees at least three
-/

open Filter Polynomial Real
open scoped Topology

namespace Erdos975

private lemma scale_floor :
    Tendsto (fun x : ℝ => scale ⌊x⌋₊ / (x * log x)) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have hlog : Tendsto (fun x : ℝ => log (⌊x⌋₊ : ℝ) / log x) atTop (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine ((h.log one_ne_zero).div_atTop tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.floor_pos.mpr hx.le)
    rw [Real.log_div hn.ne' (by linarith), sub_div, div_self (Real.log_pos hx).ne']
  simpa only [scale, div_mul_div_comm, one_mul] using h.mul hlog

theorem tendsto_floor_iff (S : ℕ → ℝ) (c : ℝ) :
    Tendsto (fun x : ℝ => S ⌊x⌋₊ / (x * log x)) atTop (𝓝 c) ↔
    Tendsto (fun N : ℕ => S N / scale N) atTop (𝓝 c) := by
  constructor
  · intro h
    simpa only [Function.comp_apply, Function.comp_def, Nat.floor_natCast, scale] using
      h.comp tendsto_natCast_atTop_atTop
  · intro h
    have hh := (h.comp (tendsto_nat_floor_atTop (α := ℝ))).mul scale_floor
    rw [mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [(scale_atTop.comp (tendsto_nat_floor_atTop (α := ℝ))).eventually_ne_atTop 0]
      with x hx
    exact div_mul_div_cancel₀ hx

theorem degree_le_two (f : ℤ[X]) (hd : f.natDegree ≠ 0) (hd' : f.natDegree ≤ 2)
    (hi : Irreducible f) (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ => tauSum f ⌊x⌋₊ / (x * log x)) atTop (𝓝 c) := by
  obtain ⟨c,hc,hm⟩ := rho_mean f hd hi
  rcases show f.natDegree = 1 ∨ f.natDegree = 2 by omega with he|he
  · exact ⟨c,hc,(tendsto_floor_iff _ _).mpr (linear_mean he hm hpos)⟩
  · exact ⟨2*c, by positivity,(tendsto_floor_iff _ _).mpr (quadratic_mean he hm hpos)⟩

/-- After the reduction, neither positivity of the limit nor a formula for it
is needed: mere convergence of the normalized middle term suffices. -/
theorem reduce_middle :
    (∀ f : ℤ[X], f.natDegree ≠ 0 → Irreducible f → (∀ᶠ n in atTop, 1 ≤ f.eval n) →
      ∃ c > (0 : ℝ), Tendsto (fun x : ℝ => tauSum f ⌊x⌋₊ / (x * log x)) atTop (𝓝 c)) ↔
    (∀ f : ℤ[X], 3 ≤ f.natDegree → Irreducible f → (∀ᶠ n in atTop, 1 ≤ f.eval n) →
      ∃ b : ℝ, Tendsto (fun N => middleSum f N / scale N) atTop (𝓝 b)) := by
  constructor
  · intro H f hd hi hpos
    obtain ⟨c, -, hm⟩ := rho_mean f (by omega) hi
    obtain ⟨L, -, h⟩ := H f (by omega) hi hpos
    exact ⟨_, (middle_equiv (by omega) hm hpos L).mp ((tendsto_floor_iff _ _).mp h)⟩
  · intro H f hd hi hpos
    by_cases hd' : f.natDegree ≤ 2
    · exact degree_le_two f hd hd' hi hpos
    obtain ⟨c,hc,hm⟩ := rho_mean f hd hi
    obtain ⟨L,hL,ht⟩ := poly_mean_of_middle (by omega) hc hm hpos (H f (by omega) hi hpos)
    exact ⟨L, hL, (tendsto_floor_iff _ _).mpr ht⟩

end Erdos975
