import Submission.NonFano.FinalAnalysis

/-!
# The ninefold affine peak

At order `P = 9 * (2^j)^2`, the handshaking lower bound with degree `9 * (2^j - 1)`
gives a normalized coefficient of `3/2 - (3/2) / 2^j`. This uses the exact affine
order, not `FinalAnalysis.peakOrder`. All graph-theoretic inputs are hypotheses on
`f : ℕ → ℕ`.
-/

namespace NonFano.AffinePeakAnalysis

open Filter Topology Asymptotics FinalAnalysis

/-- Order of the ninefold clone of the affine plane construction. -/
abbrev affinePeakOrder (j : ℕ) : ℕ := 9 * (2 ^ j) ^ 2

/-- The finite lower bound counts both ends of each edge. -/
abbrev AffinePeakLower (f : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → affinePeakOrder j * (9 * (2 ^ j - 1)) ≤ 2 * f (affinePeakOrder j)

/-- An all-orders upper bound, with no common threshold required for different `ε`. -/
abbrev NormalizedUpper (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, powerRatio f (3 / 2) n ≤ 3 / 2 + ε

theorem affinePeakOrder_eq_nine_mul_four_pow (j : ℕ) : affinePeakOrder j = 9 * 4 ^ j := by
  rw [affinePeakOrder, sq, ← mul_pow, show (2 : ℕ) * 2 = 4 by decide]

theorem tendsto_affinePeakOrder : Tendsto affinePeakOrder atTop atTop := by
  apply tendsto_atTop_mono (f := fun j : ℕ => 4 ^ j) _
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ)))
  intro j
  rw [affinePeakOrder_eq_nine_mul_four_pow]
  exact Nat.le_mul_of_pos_left _ (by decide)

/-- The two scales agree even at order zero. -/
theorem rpow_three_halves_eq_mul_sqrt (n : ℕ) :
    (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num : 1 + (1 / 2 : ℝ) ≠ 0), Real.sqrt_eq_rpow]

theorem sqrt_affinePeakOrder (j : ℕ) : Real.sqrt (affinePeakOrder j) = 3 * (2 : ℝ) ^ j := by
  apply (Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg _) (by positivity)).2
  norm_num [affinePeakOrder, mul_pow]

variable {f : ℕ → ℕ}

/-- Normalize an upper bound for `2e` expressed with the real power `n^(3/2)`. -/
theorem normalizedUpper_of_handshaking_rpow
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      2 * (f n : ℝ) ≤ (3 + ε) * (n : ℝ) ^ (3 / 2 : ℝ)) : NormalizedUpper f := by
  intro ε hε
  filter_upwards [hu (2 * ε) (by positivity), eventually_gt_atTop (0 : ℕ)] with n h hn
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).2
  linarith only [h]

/-- Normalize the handshaking bound in its `n * √n` form. -/
theorem normalizedUpper_of_handshaking_sqrt
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      2 * (f n : ℝ) ≤ (3 + ε) * (n : ℝ) * Real.sqrt n) : NormalizedUpper f := by
  apply normalizedUpper_of_handshaking_rpow
  simpa only [rpow_three_halves_eq_mul_sqrt, mul_assoc] using hu

/-- Variant when the doubled count was already divided by `n * √n`. -/
theorem normalizedUpper_of_handshaking_ratio
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      2 * (f n : ℝ) / ((n : ℝ) * Real.sqrt n) ≤ 3 + ε) : NormalizedUpper f := by
  intro ε hε
  filter_upwards [hu (2 * ε) (by positivity)] with n h
  rw [mul_div_assoc, ← rpow_three_halves_eq_mul_sqrt] at h
  linarith only [h]

/-- Pointwise normalization of the natural-number degree bound. There is no loss
other than the explicit `(3/2) / 2^j` term, coming from degree `9 * (2^j - 1)`. -/
theorem powerRatio_affinePeak_lower {j : ℕ}
    (h : affinePeakOrder j * (9 * (2 ^ j - 1)) ≤ 2 * f (affinePeakOrder j)) :
    3 / 2 - (3 / 2) / (2 : ℝ) ^ j ≤ powerRatio f (3 / 2) (affinePeakOrder j) := by
  have hR : (affinePeakOrder j : ℝ) * (9 * ((2 : ℝ) ^ j - 1)) ≤ 2 * (f (affinePeakOrder j) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one] using (Nat.cast_le (α := ℝ)).2 h
  rw [powerRatio, rpow_three_halves_eq_mul_sqrt, sqrt_affinePeakOrder]
  have hP : 0 < (affinePeakOrder j : ℝ) := Nat.cast_pos.mpr (by unfold affinePeakOrder; positivity)
  apply (le_div_iff₀ (mul_pos hP (by positivity))).2
  calc
    _ = (affinePeakOrder j : ℝ) * (9 * ((2 : ℝ) ^ j - 1)) / 2 := by
      field_simp
      ring
    _ ≤ _ := (div_le_iff₀ (by norm_num)).2 (by linarith only [hR])

/-- The affine orders saturate the normalized upper bound. -/
theorem tendsto_powerRatio_affine_peak (hl : AffinePeakLower f) (hu : NormalizedUpper f) :
    Tendsto (fun j => powerRatio f (3 / 2) (affinePeakOrder j)) atTop (𝓝 (3 / 2)) := by
  have hsmall : Tendsto (fun j : ℕ => (3 / 2) / (2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hlo : Tendsto (fun j : ℕ => 3 / 2 - (3 / 2) / (2 : ℝ) ^ j) atTop (𝓝 (3 / 2)) := by
    simpa only [sub_zero] using hsmall.const_sub (3 / 2)
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [(tendsto_order.1 hlo).1 a ha, eventually_ge_atTop (1 : ℕ)] with j hj hj₁
    exact hj.trans_le (powerRatio_affinePeak_lower (hl j hj₁))
  · intro b hb
    filter_upwards [tendsto_affinePeakOrder.eventually (hu ((b - 3 / 2) / 2) (by linarith))]
      with j hj
    linarith only [hb, hj]

/-- A positive power equivalent would transfer saturation from the exact affine peaks
`9 * (2^j)^2` to the cofinal valleys `18 * 4^j`, contradicting `hvalley`. -/
theorem no_equiv_of_affine_peak_lower (hl : AffinePeakLower f) (hu : NormalizedUpper f)
    (hvalley : ¬ Tendsto (fun j : ℕ => powerRatio f (3 / 2) (18 * 4 ^ j)) atTop (𝓝 (3 / 2))) :
    ¬ ∃ α c : ℝ, 0 < c ∧ ((fun n => (f n : ℝ)) ~[atTop] fun n => c * (n : ℝ) ^ α) :=
  no_powerEquivalent_of_peak_valley (by norm_num : (0 : ℝ) < 3 / 2) tendsto_affinePeakOrder
    (tendsto_powerRatio_affine_peak hl hu) (tendsto_valleyOrder (k := 9) (by decide)) hvalley

/-- Rigidity may return Latin orders on a subsequence of valley exponents `J`.
For quotient-order witnesses one can obtain `hq` using
`FinalAnalysis.tendsto_div_two_pow_of_quotient` with `R = 2`. -/
theorem no_equiv_of_affine_peak_lower_of_latin_rigidity
    (hl : AffinePeakLower f) (hu : NormalizedUpper f)
    (hrigid : Tendsto (fun j : ℕ => powerRatio f (3 / 2) (18 * 4 ^ j)) atTop (𝓝 (3 / 2)) →
      ∃ q J : ℕ → ℕ, Tendsto (fun t => (q t : ℝ) / (2 : ℝ) ^ J t) atTop (𝓝 (Real.sqrt 2)) ∧
        ∀ᶠ t in atTop, PowerWindow (q t)) :
    ¬ ∃ α c : ℝ, 0 < c ∧ ((fun n => (f n : ℝ)) ~[atTop] fun n => c * (n : ℝ) ^ α) := by
  apply no_equiv_of_affine_peak_lower hl hu
  intro hv
  obtain ⟨q, J, hq, hw⟩ := hrigid hv
  exact not_eventually_powerWindow_of_sqrt_two hq hw

end NonFano.AffinePeakAnalysis
