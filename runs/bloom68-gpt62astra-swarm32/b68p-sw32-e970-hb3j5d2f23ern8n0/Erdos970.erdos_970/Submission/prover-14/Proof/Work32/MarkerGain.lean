import Submission.Proof.PairGain2
import Submission.Proof.Work32.MarkerScale

/-! # Gain on the occupied two-marker boxes

Specialize `PairGain2.pair_gain` at the lower dyadic edges of the actual markers.
The old endpoint is `q`, not the box cutoff. The bound already pays for omitting
`q`-divisible terms at the new level, and its numerator need not be positive.
-/

namespace MarkerGain32
open Finset Real MarkerBox32

/-- Uniform gain at every pair in the two half-open bands, with the constants and
logarithmic onset supplied by `PairGain2.pair_gain`. No primality assumption is needed. -/
theorem pair_gain (m : Pass31.State → ℝ) (h : PairGain2.GainLaw m) :
    ∃ c > 0, ∃ C > (0 : ℝ), ∃ L₀ > 0, ∀ {X H : ℝ},
      0 < X → 0 < H → L₀ ≤ log X → 200 ≤ log H → H ≤ X ^ (0.001 : ℝ) →
      ∀ {I J : Finset ℕ}, (∀ p ∈ I, TopBand X p) → (∀ q ∈ J, LowBand X q) →
      ∀ p ∈ I, ∀ q ∈ J,
        (c * log H - C * (1 + log (log X))) / (log X)^2 ≤
          m ⟨level X H (tag p q), cutoff (tag p q), false⟩ - m ⟨X / ((p : ℝ) * q), q, false⟩ -
            (1 + log (level X H (tag p q))) / q := by
  obtain ⟨c, hc, C, hC, L₀, hL₀, g⟩ := PairGain2.pair_gain m h
  refine ⟨c, hc, C, hC, L₀, hL₀, ?_⟩
  intro X H hX hH hLX hLH hHX I J hI hJ p hp q hq
  have tp := hI p hp
  have tq := hJ q hq
  have pp : 0 < (p : ℝ) := (rpow_pos_of_pos hX _).trans_le tp.1
  have hX1 := (log_pos_iff hX.le).mp (hL₀.trans_le hLX)
  have hq1 : (1 : ℝ) < q := (one_lt_rpow hX1 (by norm_num : (0 : ℝ) < 0.15)).trans_le tq.1
  have hq2 : 1 < q := by exact_mod_cast hq1
  obtain ⟨pLo, pHi⟩ := edge_bracket (p := p) (by exact_mod_cast pp.ne')
  obtain ⟨qLo, qHi⟩ := edge_bracket (p := q) (by omega)
  rw [show (1 / 1000 : ℝ) = 0.001 by norm_num, show (39 / 100 : ℝ) = 0.39 by norm_num,
    show (40 / 100 : ℝ) = 0.40 by norm_num, show (15 / 100 : ℝ) = 0.15 by norm_num,
    show (16 / 100 : ℝ) = 0.16 by norm_num] at g
  have gain := g hX hH hLX hLH hHX (edge_pos _) (edge_pos _) hq2
    tp.1 tp.2.le tq.1 tq.2.le pLo pHi.le qLo qHi.le
  simpa only [PairGain2.old, PairGain2.new, Pass31.State.ell, level, cutoff, tag, mul_assoc]
    using gain

/-- Lift a common (possibly negative) pairwise bound to the raw product of harmonic sums.
Only the multiplier `w0 * X / (p * q)` needs a sign. -/
theorem weighted_sum_of_pointwise {I J : Finset ℕ} {X w0 γ : ℝ} {f : ℕ → ℕ → ℝ}
    (hX : 0 ≤ X) (hw : 0 ≤ w0) (hf : ∀ p ∈ I, ∀ q ∈ J, γ ≤ f p q) :
    w0 * X * γ * (∑ p ∈ I, 1 / (p : ℝ)) * (∑ q ∈ J, 1 / (q : ℝ)) ≤
      ∑ p ∈ I, ∑ q ∈ J, w0 * X / ((p : ℝ) * q) * f p q := by
  rw [← ungroup I J (fun _ p q ↦ w0 * X / ((p : ℝ) * q) * f p q)]
  apply lower_pairs
  intro p hp q hq
  calc
    _ = w0 * X / ((p : ℝ) * q) * γ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hf p hp q hq) (by positivity)

/-- The omission-adjusted main gain, summed with the physical weight at each pair.
The constants are uniform in the supports and in `w0 ≥ 0`. -/
theorem weighted_gain (m : Pass31.State → ℝ) (h : PairGain2.GainLaw m) :
    ∃ c > 0, ∃ C > (0 : ℝ), ∃ L₀ > 0, ∀ {X H : ℝ},
      0 < X → 0 < H → L₀ ≤ log X → 200 ≤ log H → H ≤ X ^ (0.001 : ℝ) →
      ∀ {I J : Finset ℕ}, (∀ p ∈ I, TopBand X p) → (∀ q ∈ J, LowBand X q) →
      ∀ w0 : ℝ, 0 ≤ w0 →
        w0 * X * ((c * log H - C * (1 + log (log X))) / (log X)^2) *
          (∑ p ∈ I, 1 / (p : ℝ)) * (∑ q ∈ J, 1 / (q : ℝ)) ≤
        ∑ p ∈ I, ∑ q ∈ J, w0 * X / ((p : ℝ) * q) *
          (m ⟨level X H (tag p q), cutoff (tag p q), false⟩ - m ⟨X / ((p : ℝ) * q), q, false⟩ -
            (1 + log (level X H (tag p q))) / q) := by
  obtain ⟨c, hc, C, hC, L₀, hL₀, g⟩ := pair_gain m h
  refine ⟨c, hc, C, hC, L₀, hL₀, ?_⟩
  intro X H hX hH hLX hLH hHX I J hI hJ w0 hw
  exact weighted_sum_of_pointwise hX.le hw (g hX hH hLX hLH hHX hI hJ)

/-- Substitute a restricted new main once its omission error is bounded. This is
pointwise; `weighted_sum_of_pointwise` then also applies to the restricted gain. -/
theorem restricted_gain {m : Pass31.State → ℝ} {gNew : ℕ → ℕ → ℝ} {γ X H : ℝ} {p q : ℕ}
    (gain : γ ≤ m ⟨level X H (tag p q), cutoff (tag p q), false⟩ - m ⟨X / ((p : ℝ) * q), q, false⟩ -
      (1 + log (level X H (tag p q))) / q)
    (herr : |gNew p q - m ⟨level X H (tag p q), cutoff (tag p q), false⟩| ≤
      (1 + log (level X H (tag p q))) / q) :
    γ ≤ gNew p q - m ⟨X / ((p : ℝ) * q), q, false⟩ := by
  linarith only [gain, (abs_le.mp herr).1]

end MarkerGain32
