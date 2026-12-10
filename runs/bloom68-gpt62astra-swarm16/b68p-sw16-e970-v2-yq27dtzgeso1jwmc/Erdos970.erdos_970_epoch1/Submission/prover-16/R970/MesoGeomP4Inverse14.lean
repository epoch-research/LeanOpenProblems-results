import Submission.R970.DigitalDecode4

/-! Consumer of `DigitalDecode4.of_digital` and its actual code/decoder. All
sampling is p4's. Rounding is only for building a stronger grid guarantee; the
Gram rank, digital bias threshold and match density use the original real K. -/
namespace Erdos970.MesoGeom14.Decoder
open Real Filter Finset Grid4 DigitalDecode4 RadialFreeze4
open scoped Classical
noncomputable section

/-- A single natural-height threshold before all rectangles, integer frequencies,
CRT rows and terminals. The final physical caller supplies `NeZero n` and the residue-unit tests
from its scalar height facts, not from an extra inverse assumption. -/
theorem eventually_of_digital (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ H : ℕ in atTop, let L := log H; let δ := 1/L^K; let n := descriptionSamples L
    1 ≤ L → ∀ [NeZero n] {s : ℕ}, scaleAxes ⌈K⌉₊ ≤ s → ∀ {Y : ℝ}, L^(3/100:ℝ) ≤ Y → Y ≤ L^(8/100:ℝ) →
      ∀ D : PrimeBox (Fin s),
        (∀ r : D.R, (r.val:ℝ) ≤ exp (51/100*Y)) →
        (∀ r : D.R, ∀ i j : Fin s, i ≠ j →
          sqrt ((r.val:ℝ) / ((D.S i).card * ((D.S j).card:ℝ))) ≤ exp (-(4/100)*Y)) →
      ∀ k : ℤ, (∀ r : D.R, (k : ZMod r.val) ≠ 0) → ∀ {v P : ℕ}, (∀ r : D.R, P.Coprime r.val) →
      ∀ (rv : ZMod v) (label : (q : ℕ) → ZMod q), δ/2 ≤ ‖D.digitalMean (P := P) rv label k‖ →
        ∃ θ ∈ DigitalDecode4.templates D n δ k, (δ^3/1000) * D.R.card ≤
        ((DigitalDecode4.matchSet D.R (DigitalDecode4.pre rv label) θ P (DigitalDecode4.pre rv label P)).card : ℝ) := by
  have hg := eventually_grid_meso.{0,0,0} ⌈K⌉₊ (by norm_num : (0:ℝ) ≤ 102/100) (by norm_num : (0:ℝ) < 4/100)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hg] with H hG
  intro L δ n hL inst s hs Y hlo hhi D hrow hη k hk v P hP rv label hbig
  let (r : D.R) : NeZero r.val := ⟨(D.row_prime _ r.property).ne_zero⟩
  have hfit := rpow_le_rpow_of_exponent_le hL (Nat.le_ceil K)
  rw [rpow_natCast] at hfit
  have hd : 0 < δ := one_div_pos.mpr (rpow_pos_of_pos (zero_lt_one.trans_le hL) K)
  have hd' : δ ≤ 1 := (one_div_le_one_div_of_le zero_lt_one (one_le_rpow hL hK)).trans_eq (div_one 1)
  have hδ : (L^⌈K⌉₊)⁻¹ ≤ δ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (rpow_pos_of_pos (zero_lt_one.trans_le hL) K) hfit
  have gg := (hG Y hlo hhi).mono le_rfl le_rfl le_rfl
    (div_le_div_of_nonneg_right hδ (by norm_num : (0:ℝ) ≤ 2))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hL) _)) hδ 2)
      (by norm_num : (0:ℝ) ≤ 10000))
  exact DigitalDecode4.of_digital D (n := n) gg (by simpa only [Fintype.card_fin] using hs)
    (nonzeroTrialPairs_card_le_exp (fun r : D.R ↦ r.val)
      (primeCell_card_le_exp _ (fun r hr ↦ ⟨D.row_prime r hr,hrow ⟨r,hr⟩⟩)) hrow)
    hη hd hd' k hk hP rv label hbig
end
end Erdos970.MesoGeom14.Decoder
