import Submission.E773.GramPacketDefs
import Submission.E773.GramMean
import Submission.E773.GramDenseMinor

/-!
# Finite coefficient tests for the packet Gram

The only inverse statements taken as hypotheses are about the actual thin average and
parity target. A missing readout makes the corresponding packet zero. When the readouts
exist but the carrier is minor at `packetHeight H D`, the actual coefficient and the
lifted coefficient are *separately* small. No lower bound for either is assumed in the
major case.
-/

noncomputable section
namespace E773.Gram
open Finset Complex

/-- Enlarged carrier height used by both dense inverse estimates. -/
abbrev packetHeight (H D : ℕ) : ℕ := (H * D)^129

private theorem height_bounds {H D : ℕ} (hD : 2 ≤ D) (hH : 1 ≤ H) :
    2 ≤ H * D ∧ H ≤ packetHeight H D := by
  have h₁ : D ≤ H * D := by simpa using Nat.mul_le_mul_right D hH
  have h₂ : H ≤ H * D := by simpa using Nat.mul_le_mul_left H (show 1 ≤ D by omega)
  exact ⟨hD.trans h₁, h₂.trans (Nat.le_self_pow (by decide) _)⟩

private theorem enlarge_major {Y H K j : ℕ} {t : ℝ} (h : Maj Y H j t) (hHK : H ≤ K) :
    Maj Y K j t := by
  obtain ⟨q, hq, hqH, a, ha⟩ := h
  exact ⟨q, hq, hqH.trans hHK, a, ha.trans (by exact_mod_cast hHK)⟩

private theorem not_fits_of_none {Y H : ℕ} {b : Pair} (hr : readout Y H b = none) :
    ¬ ∃ r, fits Y H b r := by
  intro h
  simp [readout, h] at hr

private theorem fits_of_some {Y H : ℕ} {b : Pair} {r : Rat3} (hr : readout Y H b = some r) :
    fits Y H b r := by
  classical
  unfold readout at hr
  split at hr
  next h => cases hr; exact Classical.choose_spec h
  next => cases hr

private theorem sum_bound {ι : Type*} (S : Finset ι) {f : ι → ℂ} {B : ℝ}
    (hf : ∀ i ∈ S, ‖f i‖ ≤ B) : ‖∑ i ∈ S, f i‖ ≤ (S.card : ℝ) * B := by
  simpa only [sum_const, nsmul_eq_mul] using norm_sum_le_of_le S hf

/-- Works for both full palette rows and rows with the diagonal erased: the
normalization in either case is the *square* of the full palette cardinality. -/
private theorem avg_rows_bound {Y : ℕ} (hPal : (palette Y).Nonempty) (J : ℕ → Finset ℕ)
    (hJ : ∀ m ∈ palette Y, (J m).card ≤ (palette Y).card) {f : ℕ → ℕ → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ m ∈ palette Y, ∀ n ∈ J m, ‖f m n‖ ≤ B) :
    ‖(∑ m ∈ palette Y, ∑ n ∈ J m, f m n) / ((palette Y).card : ℂ)^2‖ ≤ B := by
  have hp : (0 : ℝ) < (palette Y).card := by exact_mod_cast hPal.card_pos
  rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (sq_pos_of_pos hp)]
  calc
    _ ≤ ((palette Y).card : ℝ) * (((palette Y).card : ℝ) * B) := sum_bound _ (fun m hm =>
      (sum_bound (J m) (hf m hm)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hJ m hm) hB))
    _ = _ := by ring

private theorem diag_bound {Y : ℕ} (hPal : (palette Y).Nonempty) {g : ℕ → ℕ → ℂ} {B : ℝ}
    (hg : ∀ m ∈ palette Y, ‖g m m‖ ≤ B) :
    ‖avgOff Y g - avgAll Y g‖ ≤ B / ((palette Y).card : ℝ) := by
  have hdiff : avgOff Y g - avgAll Y g = -(∑ m ∈ palette Y, g m m) / ((palette Y).card : ℂ)^2 := by
    unfold avgOff avgAll
    rw [← sub_div, ← sum_sub_distrib, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl; intro m hm
    rw [← sum_erase_add (palette Y) (g m) hm]
    abel
  have hp : (0 : ℝ) < (palette Y).card := by exact_mod_cast hPal.card_pos
  rw [hdiff, norm_div, norm_neg, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ (((palette Y).card : ℝ) * B) / ((palette Y).card : ℝ)^2 :=
      div_le_div_of_nonneg_right (sum_bound _ hg) (sq_nonneg _)
    _ = _ := by field_simp [hp.ne']

/-- Off-diagonal comparison plus the cost of restoring the diagonal of the
second array. -/
private theorem avg_compare {Y : ℕ} (hPal : (palette Y).Nonempty) {f g : ℕ → ℕ → ℂ}
    {A B : ℝ} (hA : 0 ≤ A)
    (hfg : ∀ m ∈ palette Y, ∀ n ∈ palette Y, ‖f m n - g m n‖ ≤ A)
    (hg : ∀ m ∈ palette Y, ‖g m m‖ ≤ B) :
    ‖avgOff Y f - avgAll Y g‖ ≤ A + B / ((palette Y).card : ℝ) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (avgOff Y g) _).trans
  apply add_le_add _ (diag_bound hPal hg)
  rw [show avgOff Y f - avgOff Y g = avgOff Y (fun m n => f m n - g m n) by
    simp only [avgOff, sum_sub_distrib, sub_div]]
  exact avg_rows_bound hPal (fun m => (palette Y).erase m) (fun _ _ => card_erase_le) hA
    (fun m hm n hn => hfg m hm n (mem_of_mem_erase hn))

/-- Absolute dense bound, even for equal axes and unrelated readouts. In particular
the total diagonal costs at most `60 / (palette Y).card` after normalization. -/
theorem dense_norm_le {Y m n : ℕ} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (b c : Pair) (r s : Rat3) : ‖dense Y m n b c r s‖ ≤ 60 := by
  have hm' := Major.palette_spec hm
  have hn' := Major.palette_spec hn
  have hY := hm'.1.pos.trans_le hm'.2.1
  have hU : 0 < longU Y := pow_pos hY _
  have hV : 0 < rootN Y * Y := Nat.mul_pos (pow_pos hY _) hY
  have hC : (bigBox Y).card ≤ 3 * (rootN Y * Y) := by
    simp only [bigBox, intBox, Int.card_Icc]; omega
  have hC' : ((bigBox Y).card : ℝ) ≤ 3 * ((rootN Y : ℝ) * Y) := by exact_mod_cast hC
  have hN : (rootN Y : ℝ) = (longU Y : ℝ) * Y := by exact_mod_cast (rfl : rootN Y = longU Y * Y)
  have h2m : (Y : ℝ) ≤ 2 * m := by exact_mod_cast hm'.2.2
  have h2n : (Y : ℝ) ≤ 2 * n := by exact_mod_cast hn'.2.2
  have hu (p : ℕ) (d : Pair) (t : Rat3) (x y : ℤ) : ‖liftAt Y p d t x y‖ ≤ 1 := by
    simpa only [Major.liftAt_row, norm_mul, Major.rowRat_norm, Major.e_norm, mul_one] using
      Major.rowArch_norm Y p d t x y
  have hrow (x : ℤ) : ‖∑ y ∈ bigBox Y, liftAt Y m b r x y * star (liftAt Y n c s x y)‖ ≤
      ((bigBox Y).card : ℝ) := by
    simpa only [mul_one] using sum_bound (bigBox Y) (B := 1) (f := fun y =>
      liftAt Y m b r x y * star (liftAt Y n c s x y)) (fun y _ => by
        rw [norm_mul, norm_star]; exact mul_le_one₀ (hu ..) (norm_nonneg _) (hu ..))
  have hmpos := hm'.1.pos
  have hnpos := hn'.1.pos
  simp only [dense, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ((paramBox Y).card : ℝ) * (bigBox Y).card := sum_bound _ (fun x _ => hrow x)
    _ ≤ (5 * (longU Y : ℝ)) * (3 * ((rootN Y : ℝ) * Y)) :=
      mul_le_mul (Mean.param_card_le Y hY) hC' (Nat.cast_nonneg _) (by positivity)
    _ = 15 * (longU Y : ℝ)^2 * ((Y : ℝ) * Y) := by rw [hN]; ring
    _ ≤ 15 * (longU Y : ℝ)^2 * ((2 * (m : ℝ)) * (2 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h2m h2n (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = _ := by ring

/-- The cross-coefficient test for `mixedRaw_lower`. The input implication refers
only to the *actual off-diagonal thin average*, never to an individual slope or to
the size of the packet Gram. -/
theorem packet_cross_bound {Y D H : ℕ} (hD : 2 ≤ D) (hH : 1 ≤ H)
    (hY : 2 * packetHeight H D < Y) (hPal : (palette Y).Nonempty)
    (hThin : ∀ b c : Pair, 1 / (D : ℝ) ≤ ‖avgOff Y (fun m n => thin Y m n b c)‖ →
      (∃ r, fits Y H b r) ∧ (∃ s, fits Y H c s) ∧ Maj Y H 2 (tau b - tau c)) :
    ∀ b c : Pair, ‖avgOff Y (fun m n => thin Y m n b c) -
      avgAll Y (fun m n => pDense Y H m n b c)‖ ≤ 2 / (D : ℝ) +
        3200 * ((H : ℝ) + (packetHeight H D : ℝ) + 1)^4 / (Y : ℝ)^97 + 200 / ((palette Y).card : ℝ) := by
  obtain ⟨hHD, hHK⟩ := height_bounds hD hH
  have hHY := (Nat.mul_le_mul_left 2 hHK).trans_lt hY
  let C : ℝ := 3200 * ((H : ℝ) + (packetHeight H D : ℝ) + 1)^4 / (Y : ℝ)^97
  let Δ : ℝ := 200 / ((palette Y).card : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hΔ : 0 ≤ Δ := by dsimp only [Δ]; positivity
  have hD₀ : 0 ≤ 1 / (D : ℝ) := by positivity
  have htwo : 1 / (D : ℝ) + 1 / D ≤ 2 / D + C + Δ := calc
    _ = 2 / (D : ℝ) := by ring
    _ ≤ _ := (le_add_of_nonneg_right hC).trans (le_add_of_nonneg_right hΔ)
  have hone := (le_add_of_nonneg_right hD₀).trans htwo
  intro b c
  change ‖avgOff Y (fun m n => thin Y m n b c) - avgAll Y (fun m n => pDense Y H m n b c)‖ ≤
    2 / (D : ℝ) + C + Δ
  have small (h : ¬ ((∃ r, fits Y H b r) ∧ (∃ s, fits Y H c s) ∧
      Maj Y (packetHeight H D) 2 (tau b - tau c))) :
      ‖avgOff Y (fun m n => thin Y m n b c)‖ ≤ 1 / (D : ℝ) := by
    apply le_of_lt <| lt_of_not_ge ?_
    intro hbig
    obtain ⟨h₁, h₂, hΓ⟩ := hThin b c hbig
    exact h ⟨h₁, h₂, enlarge_major hΓ hHK⟩
  cases hr : readout Y H b with
  | none =>
    simpa [avgAll, pDense, packet, hr] using
      (small fun h => not_fits_of_none hr h.1).trans hone
  | some r =>
    cases hs : readout Y H c with
    | none =>
      simpa [avgAll, pDense, packet, hs] using
        (small fun h => not_fits_of_none hs h.2.1).trans hone
    | some s =>
      have hb := fits_of_some hr
      have hc := fits_of_some hs
      have hkeep : avgAll Y (fun m n => pDense Y H m n b c) =
          avgAll Y (fun m n => dense Y m n b c r s) := by simp only [pDense, dense, packet, hr, hs]
      rw [hkeep]
      by_cases hΓ : Maj Y (packetHeight H D) 2 (tau b - tau c)
      · have hcmp := avg_compare (f := fun m n => thin Y m n b c) (g := fun m n => dense Y m n b c r s)
          (B := 200) hPal hC (fun _ hm _ hn => thin_dense_major_strong hm hn hb hc hΓ hHY hY)
          (fun m hm => (dense_norm_le hm hm b c r s).trans (by norm_num))
        exact hcmp.trans (add_le_add_left (le_add_of_nonneg_left (show 0 ≤ 2 / (D : ℝ) by positivity)) Δ)
      · have hdense : ‖avgAll Y (fun m n => dense Y m n b c r s)‖ ≤ 1 / (D : ℝ) :=
          avg_rows_bound hPal (fun _ => palette Y) (fun _ _ => le_rfl) hD₀
            (fun _ hm _ hn => (dense_minor hm hn hb hc hHD hΓ).le)
        exact (norm_sub_le_of_le (small fun h => hΓ h.2.2) hdense).trans htwo

/-- The mean-coefficient test for `mixedRaw_lower`. If the carrier is minor, both
the target (by the input implication) and each retained row (by `rowMean_minor`)
are small. This statement does not require a separate nonempty-palette hypothesis. -/
theorem packet_mean_bound {Y D H : ℕ} (hD : 2 ≤ D) (hH : 1 ≤ H)
    (hY : 2 * packetHeight H D < Y)
    (hParity : ∀ b : Pair, 1 / (D : ℝ) ≤ ‖parityTarget Y b‖ →
      (∃ r, fits Y H b r) ∧ Maj Y H 2 (tau b)) :
    ∀ m ∈ palette Y, ∀ b : Pair, ‖pMean Y H m b - parityTarget Y b‖ ≤ 2 / (D : ℝ) +
      4096 * (((max H (packetHeight H D) : ℕ) : ℝ) + 1)^3 / (Y : ℝ)^98 := by
  obtain ⟨hHD, hHK⟩ := height_bounds hD hH
  have hHY := (Nat.mul_le_mul_left 2 hHK).trans_lt hY
  let M : ℝ := 4096 * (((max H (packetHeight H D) : ℕ) : ℝ) + 1)^3 / (Y : ℝ)^98
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hD₀ : 0 ≤ 1 / (D : ℝ) := by positivity
  have htwo : 1 / (D : ℝ) + 1 / D ≤ 2 / D + M := calc
    _ = 2 / (D : ℝ) := by ring
    _ ≤ _ := le_add_of_nonneg_right hM
  intro m hm b
  change ‖pMean Y H m b - parityTarget Y b‖ ≤ 2 / (D : ℝ) + M
  have small (h : ¬ ((∃ r, fits Y H b r) ∧ Maj Y (packetHeight H D) 2 (tau b))) :
      ‖parityTarget Y b‖ ≤ 1 / (D : ℝ) := by
    apply le_of_lt <| lt_of_not_ge ?_
    intro hbig
    obtain ⟨hr, hτ⟩ := hParity b hbig
    exact h ⟨hr, enlarge_major hτ hHK⟩
  cases hr : readout Y H b with
  | none =>
    simpa [pMean, packet, hr] using
      (small fun h => not_fits_of_none hr h.1).trans ((le_add_of_nonneg_right hD₀).trans htwo)
  | some r =>
    have hb := fits_of_some hr
    rw [show pMean Y H m b = rowMean Y m b r by simp only [pMean, rowMean, packet, hr]]
    by_cases hτ : Maj Y (packetHeight H D) 2 (tau b)
    · exact (rowMean_major_strong hm hb hτ hHY hY).trans (le_add_of_nonneg_left (by positivity))
    · exact (norm_sub_le_of_le (rowMean_minor hm hb hHD hτ).le (small fun h => hτ h.2)).trans htwo

end E773.Gram
