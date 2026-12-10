import Submission.R970.F185.Columns

/-! # Pay the actual f185 exceptional-terminal coefficient on the original physical shell

Only a positive lower density in the full prime interval is needed; its value need not be 1/4.
The starting natural height precedes every choice of radius, axis, exceptional set and dyad. -/

namespace Erdos970.ExceptionRates9
open Filter Real Finset F185

/-- For any fixed saving exponent `u>0`, the absolute-power saving in the exceptional
cardinality beats any *fixed positive* density and the actual prescribed `Rates.gain`. -/
theorem eventually_paid (K : Rates) {dens u : ℝ} (hden : 0 < dens) (hu : 0 < u) :
    ∀ᶠ H : ℝ in atTop, ∀ R : ℝ, 1 < R → R ≤ H → ∀ S E : ℕ,
      dens * R / log R ≤ (S : ℝ) → (E : ℝ) ≤ R * H ^ (-u) → K.c₁ * E ≤ K.gain * S := by
  have hkg : 0 < K.gain / K.c₁ := div_pos K.gain_pos K.c₁_pos
  have little := (isLittleO_log_rpow_atTop hu).bound (mul_pos hkg hden)
  filter_upwards [eventually_ge_atTop (1 : ℝ), little] with H hH small R hR hRH S E hs he
  have hH₀ := zero_lt_one.trans_le hH
  have hR₀ := zero_lt_one.trans hR
  have hp := rpow_pos_of_pos hH₀ u
  have hl := log_pos hR
  have hlog : log R ≤ (K.gain / K.c₁ * dens) * H ^ u := by
    apply (log_le_log hR₀ hRH).trans
    simpa only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hH), abs_of_pos hp] using small
  apply K.exceptions_of_fraction (e := K.gain / K.c₁) _ le_rfl
  calc
    (E : ℝ) ≤ R * H ^ (-u) := he
    _ = R / H ^ u := by rw [rpow_neg hH₀.le, div_eq_mul_inv]
    _ ≤ (K.gain / K.c₁) * (dens * R / log R) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hp hl]
      have cap := mul_le_mul_of_nonneg_right hlog hR₀.le
      linarith only [cap]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hkg.le

/-- Literal consumer for f598 `LargeGraphRows10.eventually_closed_pop` and the f559
`Off`/f14 dense union. A box need only identify its prime axis with `population R`.
No uniformity in `K` is asserted; `K` is fixed before the eventual height. -/
theorem eventually_hsmall (K : Rates) {population : ℝ → Finset ℕ}
    (hpop : ∃ dens > (0 : ℝ), ∀ᶠ R : ℝ in atTop, dens * R / log R ≤ ((population R).card : ℝ)) :
    ∀ᶠ H : ℕ in atTop, ∀ {R : ℝ}, (H : ℝ) ^ (0.37 : ℝ) ≤ R →
      R ≤ (H : ℝ) ^ (0.43 : ℝ) → ∀ {S E : Finset ℕ}, S = population R →
      ((E.card : ℝ) ≤ R * (H : ℝ) ^ (-1/12500 : ℝ)) → K.c₁ * E.card ≤ K.gain * S.card := by
  obtain ⟨dens, hd, hp⟩ := hpop
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hp
  have grow : Tendsto (fun H : ℕ => (H : ℝ) ^ (0.37 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have save := (eventually_paid K hd (show 0 < (1/12500 : ℝ) by norm_num)).natCast_atTop
  filter_upwards [save, grow.eventually_ge_atTop R₀, grow.eventually_gt_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with H pay hH₀ hH₁ hH R hlo hhi S E hS he
  have hRH := hhi.trans (rpow_le_rpow_of_exponent_le hH (show (0.43 : ℝ) ≤ 1 by norm_num))
  rw [rpow_one] at hRH
  subst S
  exact pay R (hH₁.trans_le hlo) hRH _ _ (hR₀ R (hH₀.trans hlo)) (by simpa only [neg_div] using he)

/-- The same comparison with the explicit rational exponents of a producer certificate. -/
theorem eventually_hsmall_frac (K : Rates) {population : ℝ → Finset ℕ}
    (hpop : ∃ dens > (0 : ℝ), ∀ᶠ R : ℝ in atTop, dens * R / log R ≤ ((population R).card : ℝ)) :
    ∀ᶠ H : ℕ in atTop, ∀ {R : ℝ}, (H : ℝ) ^ (37/100 : ℝ) ≤ R →
      R ≤ (H : ℝ) ^ (43/100 : ℝ) → ∀ {S E : Finset ℕ}, S = population R →
      ((E.card : ℝ) ≤ R * (H : ℝ) ^ (-1/12500 : ℝ)) → K.c₁ * E.card ≤ K.gain * S.card := by
  filter_upwards [eventually_hsmall K hpop] with H pay R lo hi S E eq he
  exact pay (by convert lo using 1; norm_num) (by convert hi using 1; norm_num) eq he

end Erdos970.ExceptionRates9
