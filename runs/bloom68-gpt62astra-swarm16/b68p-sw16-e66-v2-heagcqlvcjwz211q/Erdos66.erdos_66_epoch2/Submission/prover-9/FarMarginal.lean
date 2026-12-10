import Submission.E66World
import Submission.NearBox
import Submission.FarWindow

/-! # Marginal activation cost of a far operand

The top tile containing `x` starts at `h * U` with `h ≥ 1`, so a scale
`Y ≤ 2 * x` costs at most `4 * h * U`. This cancels the top coordinate in
the squared raw-mass bound, leaving only the active window width. -/

namespace Erdos66.FarMarginal
open Finset Real

/-- The active window width is the factor taking the low period to the high period. -/
theorem mul_width (W : World) (i : ℕ) :
    W.L i * FarWindow.width W.radix.base (W.lo i) (W.hi i) = W.U i :=
  calc
    _ = W.L i * (W.scale i) ^ 2 :=
      congrArg (W.L i * ·) (Finset.prod_pow (W.activeSlots i) 2 W.p)
    _ = _ := W.mul_scale_sq i

/-- The untruncated canonical weight is exactly the raw mass, even on invalid contexts. -/
theorem rawMass_eq (W : World) (b : ℕ → ℝ) (v : Window.Raw) :
    NearBox.rawMass b (Fintype.card (W.Palette v)) (W.L v.era) (W.U v.era) v.top =
      (Fintype.card (W.Palette v) : ℝ) * W.scale v.era * b (v.top * W.U v.era) *
        sqrt (log (v.top * W.U v.era : ℕ)) := by
  have hL : (W.L v.era : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (W.radix.width_pos ..).ne'
  have hs : sqrt ((W.U v.era : ℝ) / W.L v.era) = W.scale v.era := by
    rw [← W.mul_scale_sq v.era, Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hL,
      sqrt_sq (Nat.cast_nonneg _)]
  simp only [NearBox.rawMass, hs, mul_assoc]

/-- Adapter for a law specifying the capped canonical weight on valid contexts only. -/
theorem hq_of_canonical (W : World) (q : Window.Raw → ℝ) (b : ℕ → ℝ)
    (hcanon : ∀ v, W.layout.valid v → q v = min 1
      ((Fintype.card (W.Palette v) : ℝ) * W.scale v.era * b (v.top * W.U v.era) *
        sqrt (log (v.top * W.U v.era : ℕ)))) :
    ∀ v, W.layout.valid v → q v ≤
      NearBox.rawMass b (Fintype.card (W.Palette v)) (W.L v.era) (W.U v.era) v.top := by
  intro v hv
  rw [hcanon v hv, rawMass_eq]
  exact min_le_right _ _

/-- Squared activation cost for either operand, with no dyadic assumption on `Y`. -/
theorem cost (W : World) (q : Window.Raw → ℝ) (b : ℕ → ℝ)
    (hb : ∀ x, b x * sqrt x ≤ 1) (hq0 : ∀ v, 0 ≤ q v)
    (hq : ∀ v, W.layout.valid v → q v ≤
      NearBox.rawMass b (Fintype.card (W.Palette v)) (W.L v.era) (W.U v.era) v.top)
    {x N Y : ℕ} (hx : 0 < x) (hxN : x ≤ 2 * N) (hY : Y ≤ 2 * x) :
    (q (W.ctx x)) ^ 2 * (Y : ℝ) ≤
      (4 * (∏ k ∈ W.activeSlots (W.ctx x).era, ((W.D k).K : ℝ)) ^ 2 * log (2 * N : ℕ)) *
        (FarWindow.width W.radix.base (W.lo (W.ctx x).era) (W.hi (W.ctx x).era) : ℕ) := by
  let v := W.ctx x
  let K := Fintype.card (W.Palette v)
  let L := W.L v.era
  let U := W.U v.era
  let w := FarWindow.width W.radix.base (W.lo v.era) (W.hi v.era)
  have hL : 0 < L := W.radix.width_pos ..
  have hU : 0 < U := W.radix.width_pos ..
  have hv : W.layout.valid v := W.layout.ctx_valid hx
  have htU : 0 < v.top * U := (W.radix.width_pos 0 v.era).trans_le hv.2.1
  have ht : 0 < v.top := Nat.pos_of_mul_pos_right htU
  have hleft : v.top * U ≤ x := Nat.div_mul_le_self x U
  have hright : x < (v.top + 1) * U := (Nat.div_lt_iff_lt_mul hU).mp (Nat.lt_succ_self _)
  have hupper : (v.top + 1) * U ≤ 2 * (v.top * U) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right U (by omega)
  have hw : L * w = U := mul_width W v.era
  have hYw : Y ≤ 4 * (L * v.top) * w := calc
    Y ≤ 4 * (v.top * U) := by omega
    _ = _ := by rw [← hw]; ring
  have hlog0 : 0 ≤ log (v.top * U : ℕ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ v.top * U from htU))
  have hlog : log (v.top * U : ℕ) ≤ log (2 * N : ℕ) :=
    log_le_log (by exact_mod_cast htU) (by exact_mod_cast hleft.trans hxN)
  have hmul : q v * sqrt (L * v.top : ℕ) ≤ (K : ℝ) * sqrt (log (v.top * U : ℕ)) :=
    (le_div_iff₀ (sqrt_pos.2 (by exact_mod_cast Nat.mul_pos hL ht))).mp
      ((hq v hv).trans (NearBox.rawMass_le hb K hL hU ht))
  have hsq : (q v) ^ 2 * (L * v.top : ℕ) ≤ (K : ℝ) ^ 2 * log (2 * N : ℕ) := calc
    _ ≤ (K : ℝ) ^ 2 * log (v.top * U : ℕ) := by
      simpa only [mul_pow, sq_sqrt (Nat.cast_nonneg _), sq_sqrt hlog0] using
        pow_le_pow_left₀ (mul_nonneg (hq0 v) (sqrt_nonneg _)) hmul 2
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
  have hK : (K : ℝ) = ∏ k ∈ W.activeSlots v.era, ((W.D k).K : ℝ) := by
    simp only [K, W.card_palette, Nat.cast_prod]
  calc
    _ ≤ (q v) ^ 2 * (4 * ((L * v.top : ℕ) : ℝ) * w) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hYw) (sq_nonneg _)
    _ = 4 * ((q v) ^ 2 * (L * v.top : ℕ)) * w := by ring
    _ ≤ 4 * ((K : ℝ) ^ 2 * log (2 * N : ℕ)) * w := by gcongr
    _ = _ := by rw [hK]; ring

end Erdos66.FarMarginal
