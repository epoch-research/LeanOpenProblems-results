import Submission.Proof.EdgeLeading

/-! # Matching the discrete direct cap at the cube cut

Keep the exact child lengths `T/p` in the main term. Only the *loss* from
estimating the odd prime windows needs a bound on prime harmonic mass.
The same width works on the whole band, and the active-root envelope already
budgets both `h/log T` and `1/h` in primary units.
-/

namespace Erdos970.Research.Brun.Edge.CubeMatch
open Finset Real Filter
noncomputable section

/-- Up to the closed square, a primary child/parent ratio costs at most
`2/p`. No asymptotic for the sum of those ratios is needed. -/
theorem primary_ratios_le_harmonic {T s : ℝ} (hT : 1 < T) (hs : 2 ≤ s) :
    (∑ p ∈ edgeChildren T s 2, primaryUnit (T/p) / primaryUnit T) ≤
      2 * ∑ p ∈ edgeChildren T s 2, (p : ℝ)⁻¹ := by
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hv := one_le_childParam_of_mem_edgeChildren hT le_rfl hs hp
  rw [primaryUnit_child_ratio hT (mem_edgeChildren.mp hp).1 (zero_lt_one.trans_le hv)]
  simp only [div_eq_mul_inv, one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [inv_le_one_of_one_le₀ hv]) (by positivity)

/-- An absolute bound for the direct cap in parent units, including when
`s = 3`: the prime at the *lower* endpoint of the band is excluded. -/
theorem direct_cap_le {T s : ℝ} (hT : 1 < T) (hs : 2 ≤ s) (hs₃ : s ≤ 3) (hL : 3 ≤ log T) :
    (∑ p ∈ edgeChildren T s 2, 2 * primaryUnit (T/p)) ≤
      (4 * exitHarmonicConst) * primaryUnit T := by
  have hsub : edgeChildren T s 2 ⊆ exitChildren T s 2 := by
    intro p hp
    refine mem_exitChildren.mpr ⟨hp, ?_⟩
    have hv := ((mem_edgeChildren_param_iff hT le_rfl hs).mp hp).2.2
    linarith only [hv, hs₃]
  have h := (primary_ratios_le_harmonic hT hs).trans
    (mul_le_mul_of_nonneg_left (exit_harmonic_le hT le_rfl hs hL hsub) (by norm_num))
  have hg : 0 < primaryUnit T := div_pos (zero_lt_one.trans hT) (log_pos hT)
  rw [← sum_div] at h
  rw [← mul_sum]
  linarith only [(div_le_iff₀ hg).mp h]

/-- The drift bound for a single prime window, using `log(T/p) ≥ log T/2`
so that the relative loss is independent of the child. -/
private theorem window_lower {T s h : ℝ} {p : ℕ} (hT : 1 < T) (hs : 2 ≤ s) (hh : 0 < h)
    (hp : p ∈ edgeChildren T s 2) :
    2 * primaryUnit (T/p) * (1 - (3*h/log T + primeReciprocalConst/h)) ≤
      ∑ r ∈ Boundary.windowPrimes h (T/p), Parity.parityWeight (-1) h (T/p) r := by
  have hp' := (mem_edgeChildren.mp hp).1
  have hv := one_le_childParam_of_mem_edgeChildren hT le_rfl hs hp
  have ht : (2 : ℝ) ≤ T/p := (Nat.cast_le.mpr hp'.two_le : (2 : ℝ) ≤ p).trans
    (prime_le_child_length hT hp' hv)
  have hlog := half_log_le_log_child_length hT hp' hv
  have hf : 3*h/(2*log (T/p)) ≤ 3*h/log T :=
    div_le_div_of_nonneg_left (by positivity) (log_pos hT) (by linarith only [hlog])
  have ht₀ := zero_lt_one.trans (one_lt_two.trans_le ht)
  have hℓ := log_pos (one_lt_two.trans_le ht)
  rw [primaryUnit, ← mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (Boundary.odd_prime_drift hh ht).1
  linarith only [hf]

/-- Both terms of the root-relative drift fit the existing exit allowance.
In particular no separate choice of width for the boundary mass is made. -/
private theorem drift_le_budget {T h : ℝ} (hT : 1 < T) (hh : 0 < h) :
    (3*h/log T + primeReciprocalConst/h) * primaryUnit T ≤ exitPointConst * exitBudget h T := by
  have hC := primeReciprocalConst_pos
  have h₁ : 3 ≤ exitPointConst := by unfold exitPointConst; nlinarith only [hC, sq_nonneg primeReciprocalConst]
  have h₂ : primeReciprocalConst ≤ exitPointConst := by
    unfold exitPointConst; nlinarith only [hC, sq_nonneg primeReciprocalConst]
  have hcoef := (mul_le_mul_of_nonneg_right h₁ hh.le).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) exitPointConst_pos.le)
  have hF : 0 ≤ secondaryUnit T := div_nonneg (zero_lt_one.trans hT).le (sq_nonneg _)
  have hG : 0 ≤ primaryUnit T := (div_pos (zero_lt_one.trans hT) (log_pos hT)).le
  calc
    _ = (3*h) * secondaryUnit T + primeReciprocalConst * (1/h * primaryUnit T) := by
      unfold primaryUnit secondaryUnit; ring
    _ ≤ (exitPointConst * (h+1)) * secondaryUnit T + exitPointConst * (1/h * primaryUnit T) :=
      add_le_add (mul_le_mul_of_nonneg_right hcoef hF)
        (mul_le_mul_of_nonneg_right h₂ (mul_nonneg (one_div_pos.mpr hh).le hG))
    _ = _ := by unfold exitBudget; ring

/-- The exact, disjoint semiprime subsum pays the direct cap up to one root
exit budget. This comparison concerns the *even model*, not a row of `liv`. -/
theorem model_direct_cap_le {T s h : ℝ} (hT : 1 < T) (hs : 2 ≤ s) (hs₃ : s ≤ 3)
    (hh : 0 < h) (hL : 3 ≤ log T) :
    (∑ p ∈ edgeChildren T s 2, 2 * primaryUnit (T/p)) ≤
      Model.sifted 1 h T (Nat.primesLE ⌊T^(1/s)⌋₊) + exitSumConst * exitBudget h T := by
  let D := ∑ p ∈ edgeChildren T s 2, 2 * primaryUnit (T/p)
  let E := 3*h/log T + primeReciprocalConst/h
  have hmodel : D * (1-E) ≤ Model.sifted 1 h T (Nat.primesLE ⌊T^(1/s)⌋₊) := calc
    _ = ∑ p ∈ edgeChildren T s 2, 2 * primaryUnit (T/p) * (1-E) := sum_mul ..
    _ ≤ ∑ p ∈ edgeChildren T s 2, ∑ r ∈ Boundary.windowPrimes h (T/p),
          Parity.parityWeight (-1) h (T/p) r := sum_le_sum fun _ hp => window_lower hT hs hh hp
    _ ≤ _ := by
      rw [Model.sifted_eq_targets]
      simpa only [sqrt_eq_rpow, Boundary.primeBand, edgeChildren] using
        Boundary.semiprime_subsum (zero_lt_one.trans hT) hh.le (T^(1/s))
  have hE : 0 ≤ E := by dsimp only [E]; positivity [log_pos hT, primeReciprocalConst_pos]
  have hloss : D * E ≤ exitSumConst * exitBudget h T := calc
    _ ≤ ((4 * exitHarmonicConst) * primaryUnit T) * E :=
      mul_le_mul_of_nonneg_right (direct_cap_le hT hs hs₃ hL) hE
    _ = (4 * exitHarmonicConst) * (E * primaryUnit T) := by ring
    _ ≤ (4 * exitHarmonicConst) * (exitPointConst * exitBudget h T) :=
      mul_le_mul_of_nonneg_left (drift_le_budget hT hh) (by positivity [exitHarmonicConst_pos])
    _ = _ := by unfold exitSumConst; ring
  change D ≤ _
  linarith only [hmodel, hloss]

/-- Uniform in the cutoff `2 ≤ s ≤ 3` and in every coprime row, *after*
choosing the threshold in `T`. The right-hand side uses the actual interval,
and the left-hand side keeps the discrete cap, with no prime integral. -/
theorem direct_cap_le_liv_uniform (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ T : ℝ in atTop,
    ∀ s : ℝ, 2 ≤ s → s ≤ 3 →
    ∀ {d : ℕ}, 0 < d → (∀ q ∈ Nat.primesLE ⌊T^(1/s)⌋₊, d.Coprime q) →
    ∀ (a : ℤ) (m : ℕ), (m : ℝ)/d = T →
      (∑ p ∈ edgeChildren T s 2, 2 * primaryUnit (T/p)) ≤
        ((liv (Nat.primesLE ⌊T^(1/s)⌋₊) d a m).card : ℝ) + δ * primaryUnit T := by
  filter_upwards [eventually_exists_envelope (by norm_num : (2 : ℝ) < 3) (half_pos hδ),
    eventually_ge_atTop (2 : ℝ)] with T hsched hT
  obtain ⟨V,h,A,B,cert,hV,_,hw,herr⟩ := hsched
  have hh := zero_lt_one.trans_le cert.width
  have hT₁ := one_lt_two.trans_le hT
  have hL : 3 ≤ log T := by linarith only [hw, cert.width]
  -- At the active root the *same* allowance pays for the drift loss.
  have hb := cert.budget hT le_rfl (by norm_num : (2 : ℝ) ≤ 3) hV hw
  have hseed : 0 ≤ Model.seedError h T := by
    unfold Model.seedError
    positivity [Parity.massBudget_pos, log_pos hT₁, zero_lt_one.trans hT₁]
  have hδG : 0 ≤ δ * primaryUnit T := mul_nonneg hδ.le (div_pos (zero_lt_one.trans hT₁) (log_pos hT₁)).le
  intro s hs hs₃ d hd hc a m hm
  have hmodel := model_direct_cap_le hT₁ hs hs₃ hh hL
  have he := envelope_comparison cert _ hT le_rfl hs (hs₃.trans hV) (prefixAt_inclusive _)
    hd hc a m hm (σ := 1) (Or.inl rfl)
  have hweight : wt s = wt 3 := by
    have h3 : (3 : ℝ) ≤ b := by norm_num [b]
    simp only [wt, max_eq_left (hs₃.trans h3), max_eq_left h3]
  rw [neg_one_mul, Model.gap, neg_sub, hweight] at he
  linarith only [he, hmodel, hb, hseed, herr, hδG]

/-- The inclusive cube prefix matches the full discrete cube-to-square
cap from below at leading precision, before choosing `d`, `a`, or `m`. -/
theorem cube_direct_cap_le_liv (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ T : ℝ in atTop,
    ∀ {d : ℕ}, 0 < d → (∀ q ∈ Nat.primesLE ⌊T^(1/3 : ℝ)⌋₊, d.Coprime q) →
    ∀ (a : ℤ) (m : ℕ), (m : ℝ)/d = T →
      (∑ p ∈ edgeChildren T 3 2, 2 * primaryUnit (T/p)) ≤
        ((liv (Nat.primesLE ⌊T^(1/3 : ℝ)⌋₊) d a m).card : ℝ) + δ * primaryUnit T := by
  filter_upwards [direct_cap_le_liv_uniform δ hδ] with T h
  exact h 3 (by norm_num) le_rfl

end
end Erdos970.Research.Brun.Edge.CubeMatch
