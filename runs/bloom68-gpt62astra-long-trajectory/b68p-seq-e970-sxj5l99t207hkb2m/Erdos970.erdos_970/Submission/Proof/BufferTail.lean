import Submission.Proof.BufferTailCover
import Submission.Proof.BufferTailInversion

/-! # Conditional transfer from a buffered prefix lower count

Fix `D` *before* the length and width are given. The finite upper bound on a
cover has nominal term `8*(H-D)`, compared to `8*H-C` in the lower bound.
The fixed surplus forces a positive fraction of `√m/log m` far-label budget.
This recovers the known Iwaniec order **conditionally**; nothing in this
module proves the assumed prefix lower bound or a quadratic Jacobsthal bound.
-/
namespace Erdos970.Research.Brun.Edge.Buffer.Tail
open Filter Real
noncomputable section

/-- The shift-uniform lower input at a single length and width. -/
def LowerAt (C : ℝ) (m : ℕ) (H : ℝ) : Prop :=
  (H + 1) ^ 2 ≤ log m ∧ ∀ a : ℤ, (8 * H - C) * secondaryUnit m ≤
    ((liv (Nat.primesLE ⌊exp (log m / 2 - H)⌋₊) 1 a m).card : ℝ)

/-- A single shift and an additive surplus of one secondary unit suffice
for the finite cover-budget lower bound. -/
theorem budget_of_covered_lower {m k n : ℕ} {a : ℤ} (hn : 0 < n) (hk : n.primeFactors.card ≤ k)
    (h : Sharp.Covered n a m) {C H D : ℝ} (hL : 64 ≤ log m) (hsq : H ^ 2 ≤ log m)
    (hD : 1 ≤ D) (hDH : D ≤ H) (hgain : C + nearError + 1 ≤ 8 * D)
    (lower : (8 * H - C) * secondaryUnit m ≤ ((liv (primePrefix (log m) H) 1 a m).card : ℝ)) :
    (20 * exp D)⁻¹ * sqrt m / log m ≤ (k : ℝ) := by
  have hlog : 0 < log m := by linarith only [hL]
  have hm := zero_lt_one.trans ((log_pos_iff m.cast_nonneg).mp hlog)
  have hF : 0 < secondaryUnit m := div_pos hm (sq_pos_of_pos hlog)
  have hu := le_of_mul_le_mul_right (lower.trans (covered_upper hn hk h hL hsq hD hDH)) hF
  have hpay : 1 ≤ 20 * exp D * ((k : ℝ) * log m / sqrt m) := by linarith only [hu,hgain]
  have hs : sqrt m ≤ 20 * exp D * ((k : ℝ) * log m) :=
    (one_le_div (sqrt_pos.mpr hm)).mp (by rwa [mul_div_assoc])
  apply (div_le_iff₀ hlog).mpr
  calc
    _ ≤ (20 * exp D)⁻¹ * (20 * exp D * ((k : ℝ) * log m)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp

/-- The width need not be a chosen function: for each required floor `D`,
all sufficiently large integer lengths must have a single width that
works for every shift. Only one fixed `D` is actually queried. -/
theorem cover_budget_of_buffer_lower
    (lower : ∃ C > (0 : ℝ), ∀ D : ℝ, 1 ≤ D → ∀ᶠ m : ℕ in atTop,
      ∃ H : ℝ, D ≤ H ∧ LowerAt C m H) :
    ∃ c > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ {k n : ℕ}, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, Sharp.Covered n a m → c * sqrt m / log m ≤ (k : ℝ) := by
  obtain ⟨C, -, hC⟩ := lower
  let D := max 1 ((C + nearError + 1) / 8)
  have hD : 1 ≤ D := le_max_left ..
  have hgain : C + nearError + 1 ≤ 8 * D := by
    linarith only [show (C + nearError + 1) / 8 ≤ D from le_max_right ..]
  refine ⟨(20 * exp D)⁻¹, by positivity, ?_⟩
  have hlog : Tendsto (fun m : ℕ => log (m : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hC D hD, hlog.eventually_ge_atTop 64] with m hw hL
  obtain ⟨H, hDH, hsize, hlo⟩ := hw
  have hsq : H ^ 2 ≤ log m := by nlinarith only [hsize, hD, hDH]
  intro k n hn hk a h
  exact budget_of_covered_lower hn hk h hL hsq hD hDH hgain (hlo a)

/-- Conditional transfer with eventual existential witnesses, independent
of how a buffered lower estimate might be obtained. -/
theorem jacobsthal_of_buffer_lower
    (lower : ∃ C > (0 : ℝ), ∀ D : ℝ, 1 ≤ D → ∀ᶠ m : ℕ in atTop,
      ∃ H : ℝ, D ≤ H ∧ LowerAt C m H) :
    ∃ C' > (0 : ℝ), ∀ k : ℕ, 0 < k → (uniformLength k : ℝ) ≤
      C' * (k : ℝ) ^ 2 * (log (2 * (k : ℝ))) ^ 2 := by
  obtain ⟨c, hc, hbudget⟩ := cover_budget_of_buffer_lower lower
  exact jacobsthal_of_cover_budget hc hbudget

/-- Function interface at all large *integer* lengths. Divergence is used
only to pass the fixed outer buffer eventually. -/
theorem jacobsthal_of_buffer_function {H : ℕ → ℝ} (hinfty : Tendsto H atTop atTop)
    (hsize : ∀ᶠ m : ℕ in atTop, (H m + 1) ^ 2 ≤ log m)
    (lower : ∃ C > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ a : ℤ,
      (8 * H m - C) * secondaryUnit m ≤
        ((liv (Nat.primesLE ⌊exp (log m / 2 - H m)⌋₊) 1 a m).card : ℝ)) :
    ∃ C' > (0 : ℝ), ∀ k : ℕ, 0 < k → (uniformLength k : ℝ) ≤
      C' * (k : ℝ) ^ 2 * (log (2 * (k : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hlo⟩ := lower
  apply jacobsthal_of_buffer_lower
  refine ⟨C, hC, fun D _ => ?_⟩
  filter_upwards [hinfty.eventually_ge_atTop D, hsize, hlo] with m hD hs hm
  exact ⟨H m, hD, hs, hm⟩

end
end Erdos970.Research.Brun.Edge.Buffer.Tail
