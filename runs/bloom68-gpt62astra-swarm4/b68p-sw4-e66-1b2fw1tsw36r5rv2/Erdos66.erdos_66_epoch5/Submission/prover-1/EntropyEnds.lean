import Submission.Schedule

/-! # Entropy of the two outside fields of a near signature

`B j` includes factor `j`. The low field can thus require the extra factor
`b j + 1`, and the high quotient can start as early as `B (j - 2)`. The
product below pays for both, with natural-number division and its `+ 1`.
-/

namespace Erdos66.Schedule.Ladder
open Filter Finset Topology

variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c : ℕ} {padded : Bool}
variable (S : Ladder P a r F c padded)

/-- Bound for the outside alphabet when the target is at most `k0 * B (j + e)`. -/
def outsideSigCost (j e k0 : ℕ) : ℕ :=
  S.B (S.W.b j + 1) * (k0 * S.B (j + e) / S.B (j - 2) + 1)

/-- With the aligned active window `[b i + 1, i + 1)`, `lo` and `hi` below
are its clipped one-digit boundary cuts. Thus the two prefix indices on the
left are exactly `sigLo s t` and `sigHi s t`. This estimate is in `ℕ` and
holds even for empty startup windows. -/
theorem near_ends_le_outsideSigCost {j e k0 s t N : ℕ}
    (hs : j - 1 ≤ s ∧ s ≤ j) (ht : j - 1 ≤ t ∧ t ≤ j) (hN : N ≤ k0 * S.B (j + e)) :
    let Q := fun u ↦ ∏ f ∈ range u, S.M f
    let lo := fun i ↦ min (i + 1) (S.W.b i + 2)
    let hi := fun i ↦ max (S.W.b i + 1) i
    Q (max (lo s) (lo t)) * (N / Q (min (hi s) (hi t)) + 1) ≤ S.outsideSigCost j e k0 := by
  intro Q lo hi
  have mono : Monotone Q := fun _ _ h ↦
    Nat.le_of_dvd (prod_pos fun i _ ↦ S.M_pos i) (prod_dvd_prod_of_subset _ _ _ (range_mono h))
  have h₁ : max (lo s) (lo t) ≤ S.W.b j + 2 := by
    have hbs := S.W.bottom_mono hs.2
    have hbt := S.W.bottom_mono ht.2
    dsimp only [lo]; omega
  have h₂ : j - 2 + 1 ≤ min (hi s) (hi t) := by dsimp only [hi]; omega
  have low : Q (max (lo s) (lo t)) ≤ S.B (S.W.b j + 1) := by
    rw [S.product_formula]; exact mono h₁
  have high : S.B (j - 2) ≤ Q (min (hi s) (hi t)) := by
    rw [S.product_formula]; exact mono h₂
  exact Nat.mul_le_mul low (Nat.succ_le_succ (Nat.div_le_div hN high (S.B_pos _).ne'))

private lemma ends_L_succ (i : ℕ) : S.L (i + 1) = S.L i + Real.log (S.M (i + 1)) := by
  change Real.log (S.B (i + 1)) = _
  rw [S.next, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (S.B_pos _).ne')
    (Nat.cast_ne_zero.mpr (S.M_pos _).ne')]

/-- All factors in a trailing interval are charged at the *current* tier. -/
private lemma trailing_log_le {b j : ℕ} (hb : b ≤ j) (hk : 8 ≤ S.k j)
    (hl : 8 ≤ Real.log (S.k j)) :
    S.L j - S.L b ≤ ((j - b : ℕ) : ℝ) * (24 / (S.k j : ℝ) * S.L j) := by
  have h := increment_bounds S.L b (j - b) 0 (24 / (S.k j : ℝ) * S.L j) (by
    intro i _ hi
    rw [Nat.add_sub_of_le hb] at hi
    rw [S.ends_L_succ, add_sub_cancel_left]
    exact ⟨Real.log_natCast_nonneg _, S.max_factor_log hi hk hl⟩)
  simpa only [Nat.add_sub_of_le hb] using h.2

/-- The upper lag estimate needs no restriction on `e`: beyond the calendar's
lookahead, monotonicity of the tiers suffices for the upper half of `lag_band`. -/
private lemma forward_log_le (j e : ℕ) (hk : 32 * e ≤ S.k j) :
    S.L (j + e) - S.L j ≤ (32 * (e : ℝ) / S.k j) * S.L j := by
  have hk0 : 0 < (S.k j : ℝ) := Nat.cast_pos.mpr (S.W.positive j)
  have h : S.L (j + e) - S.L j ≤ (e : ℝ) * (16 / (S.k j : ℝ) * S.L (j + e)) ∧
      S.L (j + e) ≤ 2 * S.L j := by
    by_cases he : e ≤ c
    · exact ⟨(S.lag_band j e he).2, S.lag_le_two j e he hk⟩
    have band := (increment_bounds S.L j e 0 (16 / (S.k j : ℝ) * S.L (j + e)) (by
      intro i hi hi'
      refine ⟨sub_nonneg.mpr (S.L_strict.monotone (Nat.le_succ i)), ?_⟩
      calc
        _ ≤ 16 / (S.k i : ℝ) * S.L i := by linarith only [(S.gain_current i).2]
        _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hk0
          (Nat.cast_le.mpr (S.W.mono hi))) (S.L_strict.monotone hi'.le) (S.L_pos i).le (by positivity))).2
    refine ⟨band, ?_⟩
    have half : (e : ℝ) * (16 / (S.k j : ℝ)) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hk0]
      linarith only [show 32 * (e : ℝ) ≤ S.k j by exact_mod_cast hk]
    rw [← mul_assoc] at band
    linarith only [band, mul_le_mul_of_nonneg_right half (S.L_pos (j + e)).le]
  calc
    _ ≤ _ := h.1
    _ ≤ (e : ℝ) * (16 / (S.k j : ℝ) * (2 * S.L j)) := by gcongr; exact h.2
    _ = _ := by ring

/-- Multiplying back the integer quotient before taking logs pays for the
rounding by `log (k0 + 1)`, not by another copy of the large denominator. -/
private lemma log_quot_add_one_le {x y : ℕ} (hy : 0 < y) (hyx : y ≤ x) (k0 : ℕ) :
    Real.log (k0 * x / y + 1 : ℕ) ≤ Real.log (k0 + 1 : ℕ) + (Real.log x - Real.log y) := by
  have h : (k0 * x / y + 1) * y ≤ (k0 + 1) * x := by
    simpa only [add_mul, one_mul] using Nat.add_le_add (Nat.div_mul_le_self (k0 * x) y) hyx
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (Nat.zero_lt_succ _) hy))
    (Nat.cast_le.mpr h)
  simp only [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    (Nat.cast_ne_zero.mpr hy.ne'), Real.log_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    (Nat.cast_ne_zero.mpr (hy.trans_le hyx).ne')] at hlog
  linarith only [hlog]

/-- Explicit bound for both ends, eventually uniform over all multipliers and
lags with `32 * e ≤ k j`. The `72` charges three digits: the low boundary
and the two factors between `B (j - 2)` and `B j`. -/
theorem eventually_outsideSigCost_ratio_le : ∀ᶠ j in atTop, ∀ e k0 : ℕ, 32 * e ≤ S.k j →
    Real.log (S.outsideSigCost j e k0) / S.L j ≤
      1 / (S.k j : ℝ) ^ 2 + (72 + 32 * (e : ℝ)) / S.k j + Real.log (k0 + 1 : ℕ) / S.L j := by
  have hkt := (tendsto_natCast_atTop_atTop (R := ℝ)).comp S.W.divergent
  filter_upwards [S.bottom_ratio, S.W.eventually_width, S.W.divergent.eventually_ge_atTop 8,
    (Real.tendsto_log_atTop.comp hkt).eventually_ge_atTop 8,
    eventually_ge_atTop 2] with j hbot hw hk hl hj
  intro e k0 he
  change 8 ≤ Real.log (S.k j) at hl
  have hm : 0 < S.W.m j := Nat.cast_pos.mp <| lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (S.W.positive j))) (by linarith only [hl])) hw.1
  have hb : S.W.b j + 1 ≤ j := by have := S.W.cut j; omega
  have boundary := S.max_factor_log hb hk hl
  have bottom := (div_le_iff₀ (S.L_pos j)).1 hbot.2
  have back := S.trailing_log_le (b := j - 2) (j := j) (Nat.sub_le ..) hk hl
  rw [show j - (j - 2) = 2 by omega, Nat.cast_ofNat] at back
  have forward := S.forward_log_le j e he
  have top := log_quot_add_one_le (S.B_pos (j - 2))
    (S.B_strict.monotone (show j - 2 ≤ j + e by omega)) k0
  rw [outsideSigCost, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (S.B_pos _).ne')
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
  change (S.L (S.W.b j + 1) + _) / S.L j ≤ _
  rw [S.ends_L_succ, div_le_iff₀ (S.L_pos j), add_mul, add_mul, div_mul_cancel₀ _ (S.L_pos j).ne']
  simp only [div_eq_mul_inv] at bottom boundary back forward ⊢
  linarith only [bottom, boundary, back, forward, top]

/-- Vanishing normalized outside entropy for *any* fixed multiplier and
lookahead; in particular neither `1 ≤ k0` nor `e ≤ c` is needed. -/
theorem tendsto_log_outsideSigCost (e k0 : ℕ) :
    Tendsto (fun j ↦ Real.log (S.outsideSigCost j e k0) / S.L j) atTop (𝓝 0) := by
  have hk : Tendsto (fun j ↦ (S.k j : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp S.W.divergent
  have hL : Tendsto S.L atTop atTop := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp S.B_strict.tendsto_atTop)
  apply squeeze_zero' (Eventually.of_forall fun j ↦ div_nonneg (Real.log_natCast_nonneg _) (S.L_pos j).le)
    ((S.eventually_outsideSigCost_ratio_le.and (S.W.divergent.eventually_ge_atTop (32 * e))).mono
      fun _ h ↦ h.1 e k0 h.2)
  have hk₂ : Tendsto (fun j ↦ (S.k j : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hk
  simpa only [zero_add] using ((hk₂.const_div_atTop 1).add
    (hk.const_div_atTop (72 + 32 * (e : ℝ)))).add (hL.const_div_atTop (Real.log (k0 + 1 : ℕ)))

/-- Dyadic target bound, with integer division inside the logarithm. -/
theorem tendsto_log_outside_cost (e : ℕ) :
    Tendsto (fun j ↦ Real.log (S.B (S.W.b j + 1) *
      (2 * S.B (j + e) / S.B (j - 2) + 1) : ℕ) / S.L j) atTop (𝓝 0) :=
  S.tendsto_log_outsideSigCost e 2

end Erdos66.Schedule.Ladder
