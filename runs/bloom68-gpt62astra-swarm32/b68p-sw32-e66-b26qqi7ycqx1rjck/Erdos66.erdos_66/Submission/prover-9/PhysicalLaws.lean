import Submission.Physical
import Submission.ChartMean
import Submission.LocalRates

/-! # Calibrated chart laws from good buffered tiles

`Tile.livePairs_laws` counts complete physical words. `ChartMean.Laws` uses the same
cyclic rows, multiplied by the square of the inverse live density. The cancellation
`calibratedMass_mul_scale_sq` converts the count scale exactly to the chart radix.
-/

namespace Erdos66.ChartMean
open Finset Roll WindowProduct

/-- The chart supplies a whole-word label to `raw`; remove both guard fields first. -/
abbrev tileRaw (tile : ℕ → Tile) (j v : ℕ) : ℕ :=
  (tile j).raw (v / (tile j).s / (tile j).s)

theorem digits_eq_liveWords {c : Chart} {j : ℕ} {t : Tile} (hs : c.slot j = t.toSlot) :
    digits c j = t.liveWords := by
  unfold digits; rw [hs]; rfl

theorem hits_eq_livePairs {c : Chart} {j : ℕ} {t : Tile} (hs : c.slot j = t.toSlot) (z : ℤ) :
    hits c j z = t.livePairs z := by
  unfold hits digits Tile.livePairs
  rw [hs, filter_filter]
  exact filter_congr (fun _ _ => Iff.rfl)

theorem redHits_eq_sameRawPairs {c : Chart} {tile : ℕ → Tile} {j : ℕ}
    (hs : c.slot j = (tile j).toSlot) (z : ℤ) :
    redHits c (tileRaw tile) j z = (tile j).sameRawPairs z := by
  classical
  unfold redHits
  rw [hits_eq_livePairs hs]
  unfold Tile.sameRawPairs
  apply filter_congr
  intro a _
  unfold agrees; rw [hs]; rfl

private theorem live_card_pos (t : Tile) {e : ℝ} (hg : t.Good e) : 0 < t.liveWords.card := by
  rw [t.card_liveWords]
  exact Nat.mul_pos (pow_pos t.spos _) (t.ppos.trans_le hg.card_ge)

theorem calibratedMass_mul_scale_sq {c : Chart} {j : ℕ} {t : Tile} (hs : c.slot j = t.toSlot)
    {e : ℝ} (hg : t.Good e) : t.calibratedMass * (scale c j)^2 = ((c.slot j).r : ℝ) := by
  have hW : (t.liveWords.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (live_card_pos t hg)).ne'
  have hR : (t.radix : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr t.toSlot.pos.ne'
  rw [Tile.calibratedMass, scale, digits_eq_liveWords hs, hs]
  change _ / (t.radix : ℝ) * ((t.radix : ℝ) / t.liveWords.card)^2 = (t.radix : ℝ)
  field_simp

/-- The sharp (one ambiguous guard digit) chart tolerances, uniformly for all signed targets. -/
theorem Laws.of_tiles {c : Chart} (tile : ℕ → Tile) {err : ℕ → ℝ}
    (hslot : ∀ j, c.slot j = (tile j).toSlot) (he : ∀ j, 0 ≤ err j)
    (hg : ∀ j, (tile j).Good (err j)) :
    Laws c (tileRaw tile) (fun j => err j + (1 + err j) / (tile j).s)
      (fun j => err j * (1 + 1 / ((tile j).s : ℝ))) := by
  constructor
  · intro j
    rw [digits_eq_liveWords (hslot j)]
    exact card_pos.mp (live_card_pos _ (hg j))
  · intro j z
    let δ := err j + (1 + err j) / (tile j).s
    obtain ⟨hl, hu⟩ := abs_le.mp ((tile j).livePairs_laws (he j) (hg j) z).1
    have hl' : (1 - δ) * (tile j).calibratedMass ≤ ((tile j).livePairs z).card := by
      dsimp [δ]; linarith only [hl]
    have hu' : (((tile j).livePairs z).card : ℝ) ≤ (1 + δ) * (tile j).calibratedMass := by
      dsimp [δ]; linarith only [hu]
    rw [hits_eq_livePairs (hslot j)]
    simpa only [mul_assoc, calibratedMass_mul_scale_sq (hslot j) (hg j)] using
      And.intro (mul_le_mul_of_nonneg_right hl' (sq_nonneg (scale c j)))
        (mul_le_mul_of_nonneg_right hu' (sq_nonneg (scale c j)))
  · intro j z
    rw [redHits_eq_sameRawPairs (hslot j)]
    simpa only [mul_assoc, calibratedMass_mul_scale_sq (hslot j) (hg j)] using
      mul_le_mul_of_nonneg_right ((tile j).livePairs_laws (he j) (hg j) z).2 (sq_nonneg (scale c j))

/-- Both field tolerances can be increased pointwise, independently. -/
theorem Laws.enlarge {c : Chart} {raw : ℕ → ℕ → ℕ} {ε θ ε' θ' : ℕ → ℝ}
    (h : Laws c raw ε θ) (hε : ∀ j, ε j ≤ ε' j) (hθ : ∀ j, θ j ≤ θ' j) :
    Laws c raw ε' θ' := by
  refine ⟨h.nonempty, ?_, ?_⟩
  · intro j z
    exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left (hε j) 1) (Nat.cast_nonneg _)).trans
        (h.flat j z).1,
      (h.flat j z).2.trans (mul_le_mul_of_nonneg_right (by linarith only [hε j]) (Nat.cast_nonneg _))⟩
  · intro j z
    exact (h.red j z).trans (mul_le_mul_of_nonneg_right (hθ j) (Nat.cast_nonneg _))

private theorem rate_slack {l s : ℕ} {e : ℝ} (hs : guardNat l ≤ s)
    (he : 0 ≤ e) (hle : e ≤ rawTol l) :
    e + (1 + e) / s ≤ eta l ∧ e * (1 + 1 / (s : ℝ)) ≤ gamma l := by
  have hg := two_le_guardNat l
  have hpos : 0 < guardNat l := by omega
  have hi : (s : ℝ)⁻¹ ≤ eta l / 16 :=
    (inv_anti₀ (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hs)).trans (inv_guardNat_le l)
  have hi₁ : (s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ s by omega))
  have hmul : e * (s : ℝ)⁻¹ ≤ e := (mul_le_mul_of_nonneg_left hi₁ he).trans_eq (mul_one _)
  have hη := hle.trans (min_le_left (eta l / 16) (gamma l / 4))
  have hγ := hle.trans (min_le_right (eta l / 16) (gamma l / 4))
  simp only [div_eq_mul_inv]
  constructor <;> linarith only [hmul, hi, hη, hγ, he]

/-- Guards may exceed the schedule and the supplied raw errors may be smaller. -/
theorem Laws.of_tiles_rates_le {c : Chart} (tile : ℕ → Tile) (level : ℕ → ℕ) {err : ℕ → ℝ}
    (hslot : ∀ j, c.slot j = (tile j).toSlot) (hs : ∀ j, guardNat (level j) ≤ (tile j).s)
    (he : ∀ j, 0 ≤ err j) (hle : ∀ j, err j ≤ rawTol (level j))
    (hg : ∀ j, (tile j).Good (err j)) :
    Laws c (tileRaw tile) (fun j => eta (level j)) (fun j => gamma (level j)) :=
  (Laws.of_tiles tile hslot he hg).enlarge (fun j => (rate_slack (hs j) (he j) (hle j)).1)
    (fun j => (rate_slack (hs j) (he j) (hle j)).2)

/-- The `guardNat`/`rawTol` supply realizes exactly the master `eta`/`gamma` laws. -/
theorem Laws.of_tiles_rates {c : Chart} (tile : ℕ → Tile) (level : ℕ → ℕ)
    (hslot : ∀ j, c.slot j = (tile j).toSlot) (hs : ∀ j, (tile j).s = guardNat (level j))
    (hg : ∀ j, (tile j).Good (rawTol (level j))) :
    Laws c (tileRaw tile) (fun j => eta (level j)) (fun j => gamma (level j)) :=
  Laws.of_tiles_rates_le tile level hslot (fun j => (hs j).ge) (fun j => (rawTol_pos (level j)).le)
    (fun _ => le_rfl) hg

end Erdos66.ChartMean
