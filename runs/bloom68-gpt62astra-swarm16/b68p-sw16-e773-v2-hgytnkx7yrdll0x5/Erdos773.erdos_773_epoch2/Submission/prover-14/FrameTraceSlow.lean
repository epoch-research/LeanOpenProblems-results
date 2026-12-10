import Submission.FrameTraceFit
import Submission.SlowBudget
import Submission.RayLagDivisor773

/-! # Slow coefficients for the normalized physical trace

This imports the existing divisor-function theorem at a polynomial height; it
requires no `divcap`, conditional mass, PSD hypothesis or convergence rate. -/
namespace Erdos773.FrameTraceFit
open Filter Finset FrameLag

/-- The physical three divisor cutoffs are dominated by one fixed window
`N²`, including the lag cutoff which may exceed any constant times `N`. -/
theorem slow_T {M : ℕ → ℕ} (hm : Tendsto M atTop atTop) : Slow (N ∘ M) (T ∘ M) := by
  have hn : Tendsto (N ∘ M) atTop atTop := (tendsto_pow_atTop (by decide : 1000≠0)).comp hm
  constructor
  · filter_upwards [hn.eventually_ge_atTop 1] with k hk
    have hpos : 0 < N (M k) := hk
    have h1 : 1 ≤ (N (M k))^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (Nat.ne_of_gt hpos))
    have hh : (1:ℕ).divisors.card ≤ maxTau ((N (M k))^2) :=
      le_sup (f:=fun j : ℕ => j.divisors.card) (mem_Icc.mpr ⟨le_rfl,h1⟩)
    change (1 : ℝ) ≤ ((maxTau ((N (M k))^2) : ℕ) : ℝ)
    exact_mod_cast (by simpa using hh : 1 ≤ maxTau ((N (M k))^2))
  · intro ε hε
    filter_upwards [hn.eventually (RayLag.eventually_dBound_uniform 2 hε)] with k hk
    exact hk _ le_rfl

/-- Exact inputs to `FlatBudgetFit.scales`. They are slow *before* choosing its
bad-gcd separator. Works unchanged with `M := FlatScale.M ∘ s` on a subsequence. -/
theorem slow_coefficients {M : ℕ → ℕ} (hm : Tendsto M atTop atTop) {K : ℕ → ℝ}
    (hk : Slow (N ∘ M) K) :
    Slow (N ∘ M) (fun k => Cg (M k) (K k)) ∧ Slow (N ∘ M) (fun k => Cb (M k) (K k)) := by
  have hn : Tendsto (N ∘ M) atTop atTop := (tendsto_pow_atTop (by decide : 1000≠0)).comp hm
  have hc (c : ℝ) (h : 1 ≤ c) := Slow.const hn h
  have ht := slow_T hm
  exact ⟨(hc 324 (by norm_num)).mul ((((hc 19683 (by norm_num)).mul (hk.pow 17))).mul (ht.pow 12)),
    (hc 243 (by norm_num)).mul (((hc 1296 (by norm_num)).mul (hk.pow 5)).mul (ht.pow 6))⟩

end Erdos773.FrameTraceFit
