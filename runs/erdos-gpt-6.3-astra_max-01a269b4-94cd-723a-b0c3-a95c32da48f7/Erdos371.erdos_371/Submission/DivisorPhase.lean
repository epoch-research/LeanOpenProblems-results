import Submission.Setup
import Submission.VanDerCorput
import Submission.DPLarge
import Submission.DPSmall

/-!
# Uniform power saving for centered divisor sums

Split at frequency `N^(b/4)`. Above the cutoff we exploit oscillation of the
logarithmic phase on the cofactor scale. Below it we use cancellation of the
centered divisibility test with a root-of-unity twist. Both estimates are
uniform in the choice of divisors and weights.
-/

noncomputable section
namespace ET
open Real Filter

namespace DP

private lemma log_loss {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℝ in atTop, 2 * (1 + log N) ≤ N ^ c := by
  filter_upwards [(tendsto_rpow_atTop hc).eventually_ge_atTop 4,
    (isLittleO_log_rpow_atTop hc).bound (by norm_num : (0:ℝ) < 1/4)] with N hN hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < N ^ c by linarith)] at hlog
  linarith [le_abs_self (log N)]

private lemma absorb {N u a c : ℝ} (hN : 1 ≤ N) (ha : 2*c ≤ a) (hu : u ≤ N ^ c) :
    u * (N * N ^ (-a)) ≤ N ^ (-c) * N := by
  have hN₀ : 0 < N := by linarith
  calc
    _ ≤ N ^ c * (N * N ^ (-a)) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = N ^ (c + -a) * N := by rw [rpow_add hN₀]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hN (by linarith)) hN₀.le

end DP

/-- Centered divisor sums supported up to `N^(1-b)` have a power saving at all
frequencies in `freqs N`, with any twist of order dividing the fixed `q` that
is coprime to every divisor in the support. -/
theorem divisor_saving (b : ℝ) (hb : 0 < b) (hb' : b < 1) (q : ℕ) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℝ in Filter.atTop,
    ∀ s : Finset ℕ, (∀ d ∈ s, 0 < d ∧ (d:ℝ) ≤ N^(1-b) ∧ Nat.Coprime d q) →
    ∀ w : ℕ → ℝ, (∀ d ∈ s, |w d| ≤ 1) → ∀ z : ℂ, ‖z‖ = 1 → z^q = 1 →
    ∀ t ∈ freqs N, ‖scaled N (dyad N) (twist (divSum s w) z) t‖ ≤ N ^ (-c) := by
  obtain ⟨a, ha, h⟩ := DP.large b hb hb'
  let c := min a (3*b/4) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hca : 2*c ≤ a := by dsimp [c]; linarith [min_le_left a (3*b/4)]
  have hcb : 2*c ≤ 3*b/4 := by dsimp [c]; linarith [min_le_right a (3*b/4)]
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), h, DP.log_loss hc,
    (tendsto_rpow_atTop hc).eventually_ge_atTop (8 * (q:ℝ))] with N hN hl hlog hqN
  intro s hs w hw z hz hzq t ht
  have hN₀ : 0 < N := by linarith
  rw [scaled, norm_div, Complex.norm_of_nonneg hN₀.le, div_le_iff₀ hN₀]
  refine (DP.norm_dp_le N s hw z t).trans ?_
  rcases le_total |(t:ℝ)| (N ^ (b/4)) with ht' | ht'
  · exact (DP.small hb hN hq hs hz hzq t ht').trans (DP.absorb hN hcb hqN)
  · have hs' := fun d hd ↦ And.intro (hs d hd).1 (hs d hd).2.1
    exact (hl s hs' z hz t ht' (mem_freqs.mp ht)).trans (DP.absorb hN hca hlog)

end ET
