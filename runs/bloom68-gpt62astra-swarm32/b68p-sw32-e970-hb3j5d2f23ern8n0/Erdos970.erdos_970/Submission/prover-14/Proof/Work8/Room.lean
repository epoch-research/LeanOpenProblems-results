import FormalConjecturesUtil

/-! # Scalar room for sparse secants and long rational centers

The same natural ceiling serves for every catalog size up to `exp ((log X)^s)`.
The two natural floors below deliberately keep the unsimplified finite packing bounds.
All constants and real exponents are fixed before `X` tends to infinity.
-/

namespace Sec8.Room

open Filter Real

noncomputable section

abbrev L (X : ℕ) : ℝ := log (X : ℝ)
abbrev delta (b : ℝ) (X : ℕ) : ℝ := L X ^ (-b)
abbrev microMin (u : ℝ) (X : ℕ) : ℝ := L X ^ u
abbrev macroMin (a : ℝ) (X : ℕ) : ℝ := (X : ℝ) ^ a
abbrev scale (e : ℝ) (X : ℕ) : ℝ := exp (L X ^ e)
abbrev lineCap (δ : ℝ) : ℕ := ⌊2 / (δ ^ 2 / 2) ^ 2⌋₊
abbrev pointCap (δ : ℝ) : ℕ := ⌊2 / δ ^ 2⌋₊
abbrev threshold (t : ℝ) (X : ℕ) : ℕ := ⌈(X : ℝ) / scale t X⌉₊

/-- Separation of fixed real powers absorbs any constant. -/
theorem eventually_power_lt {s t B : ℝ} (hst : s < t) (A : ℝ) (hB : 0 < B) :
    ∀ᶠ x : ℝ in atTop, A * x ^ s < B * x ^ t := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hst)).eventually_gt_atTop (A / B)] with x hx h
  calc
    A * x ^ s < (x ^ (t - s) * B) * x ^ s :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ hB).mp h) (rpow_pos_of_pos hx _)
    _ = B * x ^ t := by rw [mul_comm _ B, mul_assoc, ← rpow_add hx, sub_add_cancel]

/-- A stretched exponential in `x` absorbs any fixed power of `x`. -/
theorem eventually_poly_lt {s : ℝ} (hs : 0 < s) (A k : ℝ) :
    ∀ᶠ x : ℝ in atTop, A * x ^ k < exp (x ^ s) := by
  have h := ((tendsto_exp_div_rpow_atTop (k / s)).comp
    (tendsto_rpow_atTop hs)).eventually_gt_atTop A
  filter_upwards [eventually_gt_atTop (0 : ℝ), h] with x hx h'
  change A < exp (x ^ s) / (x ^ s) ^ (k / s) at h'
  rw [← rpow_mul hx.le, mul_div_cancel₀ k hs.ne'] at h'
  exact (lt_div_iff₀ (rpow_pos_of_pos hx _)).mp h'

/-- Separation of stretched exponentials, allowing constants both outside and inside. -/
theorem eventually_exp_lt {s t C D : ℝ} (ht : 0 < t) (hst : s < t)
    (A B : ℝ) (hC : 0 < C) (hD : 0 < D) :
    ∀ᶠ x : ℝ in atTop, A * exp (B * x ^ s) < C * exp (D * x ^ t) := by
  filter_upwards [eventually_power_lt ht (A - log C) (half_pos hD),
    eventually_power_lt hst B (half_pos hD)] with x hx hy
  rw [rpow_zero, mul_one] at hx
  calc
    A * exp (B * x ^ s) ≤ exp A * exp (B * x ^ s) := by
      gcongr
      linarith only [add_one_le_exp A]
    _ = exp (A + B * x ^ s) := (exp_add _ _).symm
    _ < exp (log C + D * x ^ t) := exp_lt_exp.mpr (by linarith only [hx, hy])
    _ = C * exp (D * x ^ t) := by rw [exp_add, exp_log hC]

private theorem rpow_mul_four {l : ℝ} (hl : 0 ≤ l) (b : ℝ) :
    l ^ (4 * b) = (l ^ b) ^ 4 := by
  simpa only [Nat.cast_ofNat, mul_comm b] using rpow_mul_natCast hl b 4

private theorem rpow_mul_two {l : ℝ} (hl : 0 ≤ l) (b : ℝ) :
    l ^ (2 * b) = (l ^ b) ^ 2 := by
  simpa only [Nat.cast_ofNat, mul_comm b] using rpow_mul_natCast hl b 2

private theorem caps_le {l : ℝ} (hl : 0 < l) (b : ℝ) :
    (lineCap (l ^ (-b)) : ℝ) ≤ 8 * l ^ (4 * b) ∧
    (pointCap (l ^ (-b)) : ℝ) ≤ 2 * l ^ (2 * b) := by
  have hδ : 0 < l ^ (-b) := rpow_pos_of_pos hl _
  have hb : l ^ b ≠ 0 := (rpow_pos_of_pos hl _).ne'
  constructor
  · refine (Nat.floor_le (by positivity)).trans_eq ?_
    rw [rpow_neg hl.le, rpow_mul_four hl.le]
    field_simp
    ring
  · refine (Nat.floor_le (by positivity)).trans_eq ?_
    rw [rpow_neg hl.le, rpow_mul_two hl.le]
    field_simp

private theorem micro_bound {l c₀ b u H : ℝ} (hl : 0 < l) (hc₀ : 0 ≤ c₀)
    (hK : 1 ≤ log (l ^ u)) (hH : H ≤ 3 * l)
    (hsmall : 24 * c₀ * l ^ (1 + 4*b) ≤ l ^ u) :
    (c₀ / l ^ u) * (H / log (l ^ u)) ≤ ((l ^ (-b)) ^ 2 / 2) ^ 2 / 2 := by
  have hKpos : 0 < log (l ^ u) := zero_lt_one.trans_le hK
  have hdiv : H / log (l ^ u) ≤ 3 * l := (div_le_iff₀ hKpos).mpr <|
    hH.trans (le_mul_of_one_le_right (by positivity) hK)
  rw [rpow_add hl, rpow_one, rpow_mul_four hl.le] at hsmall
  refine (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans ?_
  rw [rpow_neg hl.le]
  have h₁ := rpow_pos_of_pos hl b
  have h₂ := rpow_pos_of_pos hl u
  field_simp
  linarith only [hsmall]

private theorem log_bounds {X : ℕ} (hX : 2 ≤ X) :
    log (2 * (X : ℝ) ^ 2) ≤ 3 * L X ∧ log (2 * (X : ℝ) ^ 3) ≤ 4 * L X := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast show 0 < X by omega
  have h : log 2 ≤ L X := log_le_log (by norm_num) (by exact_mod_cast hX)
  constructor <;> rw [log_mul (by norm_num) (by positivity), log_pow] <;>
    norm_num <;> linarith only [h]

/-- The real gap before the chosen ceiling is large even after subtracting one. -/
private theorem ceil_bounds {x T : ℝ} (hT : 0 < T) (hy : 2 ≤ x / T) :
    let M := ⌈x / T⌉₊
    2 ≤ M ∧ 1 + (M : ℝ) ≤ 2 * (x / T) ∧ x / ((M - 1 : ℕ) : ℝ) ≤ 2 * T := by
  let M := ⌈x / T⌉₊
  have hlo : x / T ≤ M := Nat.le_ceil _
  have hhi : (M : ℝ) < x / T + 1 := Nat.ceil_lt_add_one (by linarith only [hy])
  have hM : 2 ≤ M := by exact_mod_cast hy.trans hlo
  refine ⟨hM, by linarith only [hy, hhi], ?_⟩
  have hm : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast show 0 < M-1 by omega
  apply (div_le_iff₀ hm).mpr
  rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have hg : x / T ≤ 2 * ((M : ℝ) - 1) := by linarith only [hy, hlo]
  linarith only [(div_le_iff₀ hT).mp hg]

private theorem macro_bound {J n : ℕ} {E Q R q₀ : ℝ}
    (hQ : 0 < Q) (hJ : (J : ℝ) ≤ E) (hn : (n : ℝ) ≤ E)
    (hR : R ≤ E) (h₅ : E ^ 5 ≤ q₀ / 2 * Q) :
    ((J * n : ℕ) : ℝ) ^ 2 * ((1 / Q) * R) ≤ q₀ / 2 := by
  have hE : 0 ≤ E := (Nat.cast_nonneg J).trans hJ
  rw [Nat.cast_mul]
  calc
    _ = (((J : ℝ) * n) ^ 2 * R) / Q := by ring
    _ ≤ E ^ 5 / Q := by
      apply div_le_div_of_nonneg_right _ hQ.le
      calc
        _ ≤ ((J : ℝ) * n) ^ 2 * E := mul_le_mul_of_nonneg_left hR (sq_nonneg _)
        _ ≤ (E * E) ^ 2 * E := by gcongr
        _ = E ^ 5 := by ring
    _ ≤ _ := (div_le_iff₀ hQ).mpr h₅

private theorem discard_bound {J n m M : ℕ} {l E x T ε z : ℝ}
    (hl : 0 < l) (hx : 0 ≤ x) (hT : 0 < T) (hJ : (J : ℝ) ≤ E)
    (hn : (n : ℝ) ≤ E) (hm : (m : ℝ) ≤ E) (hM : 1 + (M : ℝ) ≤ 2 * (x / T))
    (hw : l ^ z ≤ E) (hl₂ : l ^ 2 ≤ E) (h₄ : 2 * E ^ 4 ≤ ε * T) :
    ((J * (m + n * M) : ℕ) : ℝ) * l ^ z ≤ ε * x / l ^ 2 := by
  have hE : 0 ≤ E := (Nat.cast_nonneg J).trans hJ
  have hmixed : (m : ℝ) + n * M ≤ E * (2 * (x / T)) := calc
    _ ≤ E + E * M := by gcongr
    _ = E * (1 + M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hM hE
  apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
  push_cast
  calc
    _ ≤ E * (E * (2 * (x / T))) * E * E := by gcongr
    _ = (2 * E ^ 4 / T) * x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hT).mpr h₄) hx

theorem tendsto_L : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The secant overlap is small already for the minimum micro prime. -/
theorem eventually_micro {b u c₀ : ℝ} (hb : 0 < b) (hu : 1 + 4*b < u) (hc₀ : 0 ≤ c₀) :
    ∀ᶠ X : ℕ in atTop, (c₀ / microMin u X) * (log (2 * (X : ℝ) ^ 2) / log (microMin u X)) ≤
      (delta b X ^ 2 / 2) ^ 2 / 2 := by
  have hu₀ : 0 < u := by linarith only [hb, hu]
  filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_L.eventually_gt_atTop 0,
    ((tendsto_log_atTop.comp (tendsto_rpow_atTop hu₀)).comp tendsto_L).eventually_ge_atTop 1,
    tendsto_L.eventually (eventually_power_lt hu (24*c₀) one_pos)] with X hX hl hK hsmall
  exact micro_bound hl hc₀ hK (log_bounds hX).1 (by simpa only [one_mul] using hsmall.le)

private theorem eventually_poly_bounds (b z : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ X : ℕ in atTop, (lineCap (delta b X) : ℝ) ≤ scale s X ∧
      (pointCap (delta b X) : ℝ) ≤ scale s X ∧ L X ^ z ≤ scale s X ∧
      L X ^ 2 ≤ scale s X ∧ 4 * L X ≤ scale s X := by
  filter_upwards [tendsto_L.eventually_gt_atTop 0,
    tendsto_L.eventually (eventually_poly_lt hs 8 (4*b)),
    tendsto_L.eventually (eventually_poly_lt hs 2 (2*b)),
    tendsto_L.eventually (eventually_poly_lt hs 1 z),
    tendsto_L.eventually (eventually_poly_lt hs 1 2),
    tendsto_L.eventually (eventually_poly_lt hs 4 1)] with X hl hn hm hw hl₂ h4
  obtain ⟨hn', hm'⟩ := caps_le hl b
  exact ⟨hn'.trans hn.le, hm'.trans hm.le, by simpa only [one_mul] using hw.le,
    by simpa only [one_mul, rpow_two] using hl₂.le, by simpa only [rpow_one] using h4.le⟩

private theorem eventually_exp_bounds {s t r a q₀ ε : ℝ}
    (hs : 0 < s) (hst : s < t) (htr : t < r) (hr : r < 1)
    (ha : 0 < a) (hq₀ : 0 < q₀) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 2 ≤ (X : ℝ) / scale t X ∧
      scale s X ^ 5 ≤ q₀ / 2 * macroMin a X ∧ 2 * scale s X ^ 4 ≤ ε * scale t X ∧
      2 * scale t X < scale r X ∧ scale r X < macroMin a X := by
  have ht₁ := htr.trans hr
  have hs₁ := hst.trans ht₁
  have ht₀ := hs.trans hst
  have hr₀ := ht₀.trans htr
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_L.eventually (eventually_exp_lt one_pos ht₁ 2 1 one_pos one_pos),
    tendsto_L.eventually (eventually_exp_lt one_pos hs₁ 1 5 (half_pos hq₀) ha),
    tendsto_L.eventually (eventually_exp_lt ht₀ hst 2 4 hε one_pos),
    tendsto_L.eventually (eventually_exp_lt hr₀ htr 2 1 one_pos one_pos),
    tendsto_L.eventually (eventually_exp_lt one_pos hr 1 1 one_pos ha)] with X hX hY h₅ h₄ htr' hra
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hxa : exp (a * L X) = macroMin a X := by rw [mul_comm, exp_mul, exp_log hx]
  have e5 : exp (5 * L X ^ s) = scale s X ^ 5 := exp_nat_mul _ 5
  have e4 : exp (4 * L X ^ s) = scale s X ^ 4 := exp_nat_mul _ 4
  simp only [rpow_one, one_mul, hxa, e5, e4, L, exp_log hx] at hY h₅ h₄ htr' hra
  exact ⟨(le_div_iff₀ (exp_pos _)).mpr hY.le, h₅.le, h₄.le, htr', hra⟩

/-- All the scalar inputs for a single long threshold, uniformly in the natural catalog
size `J`. Its default value is the explicit natural ceiling `threshold t X`. -/
structure Bounds (b u a q₀ c₀ z ε s t r : ℝ) (X : ℕ) (M : ℕ := threshold t X) : Prop where
  log_one_lt : 1 < L X
  delta_pos : 0 < delta b X
  delta_lt_one : delta b X < 1
  microMin_gt_one : 1 < microMin u X
  macroMin_gt_one : 1 < macroMin a X
  nodeMax_one_le : 1 ≤ L X ^ z
  threshold_ge_two : 2 ≤ M
  micro : (c₀ / microMin u X) * (log (2 * (X : ℝ) ^ 2) / log (microMin u X)) ≤
    (delta b X ^ 2 / 2) ^ 2 / 2
  «macro» (J : ℕ) (hJ : (J : ℝ) ≤ scale s X) :
    ((J * lineCap (delta b X) : ℕ) : ℝ) ^ 2 *
      ((1 / macroMin a X) * (log (2 * (X : ℝ) ^ 3) / log (macroMin a X))) ≤ q₀ / 2
  discard (J : ℕ) (hJ : (J : ℝ) ≤ scale s X) :
    ((J * (pointCap (delta b X) + lineCap (delta b X) * M) : ℕ) : ℝ) * L X ^ z ≤
      ε * (X : ℝ) / L X ^ 2
  ratio : (X : ℝ) / ((M - 1 : ℕ) : ℝ) < scale r X
  scale_lt_macro : scale r X < macroMin a X

/-- **Scalar room.** The explicit `threshold t X` works eventually, before the choice
of `J`. Neither cutoffs nor thresholds depend on microscopic weights or CRT labels. -/
theorem eventually_bounds {b u a q₀ c₀ z ε s t r : ℝ}
    (hb : 0 < b) (hu : 1 + 4*b < u) (ha : 0 < a) (hq₀ : 0 < q₀) (hc₀ : 0 ≤ c₀)
    (hz : 0 ≤ z) (hε : 0 < ε) (hs : 0 < s) (hst : s < t) (htr : t < r) (hr : r < 1) :
    ∀ᶠ X : ℕ in atTop, Bounds b u a q₀ c₀ z ε s t r X := by
  have hQlog : ∀ᶠ X : ℕ in atTop, 1 ≤ log (macroMin a X) :=
    ((tendsto_log_atTop.comp (tendsto_rpow_atTop ha)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_L.eventually_gt_atTop 1, hQlog,
    eventually_micro hb hu hc₀, eventually_poly_bounds b z hs,
    eventually_exp_bounds hs hst htr hr ha hq₀ hε] with X hX hl hQ hμ hpoly hexp
  obtain ⟨hn, hm, hw, hl₂, h4⟩ := hpoly
  obtain ⟨hY, h₅, h₄, htr', hra⟩ := hexp
  have hl₀ := zero_lt_one.trans hl
  have hx : 1 < (X : ℝ) := by exact_mod_cast show 1 < X by omega
  have hmacro : 1 < macroMin a X := one_lt_rpow hx ha
  have hR : log (2 * (X : ℝ) ^ 3) / log (macroMin a X) ≤ scale s X := calc
    _ ≤ 4 * L X := (div_le_iff₀ (zero_lt_one.trans_le hQ)).mpr <|
      (log_bounds hX).2.trans (le_mul_of_one_le_right (by positivity) hQ)
    _ ≤ _ := h4
  obtain ⟨hM, hM', hratio⟩ := ceil_bounds (exp_pos _) hY
  exact {
    log_one_lt := hl
    delta_pos := rpow_pos_of_pos hl₀ _
    delta_lt_one := rpow_lt_one_of_one_lt_of_neg hl (neg_lt_zero.mpr hb)
    microMin_gt_one := one_lt_rpow hl (by linarith only [hb, hu])
    macroMin_gt_one := hmacro
    nodeMax_one_le := one_le_rpow hl.le hz
    threshold_ge_two := hM
    micro := hμ
    «macro» := fun J hJ => macro_bound (zero_lt_one.trans hmacro) hJ hn hR h₅
    discard := fun J hJ => discard_bound hl₀ (Nat.cast_nonneg X) (exp_pos _) hJ hn hm hM' hw hl₂ h₄
    ratio := hratio.trans_lt htr'
    scale_lt_macro := hra }

variable {b u a q₀ c₀ z ε s t r : ℝ} {X M : ℕ}

/-- Existential form, retaining the formula for the witness. -/
theorem eventually_exists_threshold
    (hb : 0 < b) (hu : 1 + 4*b < u) (ha : 0 < a) (hq₀ : 0 < q₀) (hc₀ : 0 ≤ c₀)
    (hz : 0 ≤ z) (hε : 0 < ε) (hs : 0 < s) (hst : s < t) (htr : t < r) (hr : r < 1) :
    ∀ᶠ X : ℕ in atTop, ∃ M : ℕ, M = threshold t X ∧ Bounds b u a q₀ c₀ z ε s t r X M :=
  (eventually_bounds hb hu ha hq₀ hc₀ hz hε hs hst htr hr).mono fun _ h => ⟨_, rfl, h⟩

namespace Bounds

variable (h : Bounds b u a q₀ c₀ z ε s t r X M)
include h

/-- Real quotient, alternatively taking subtraction *after* casting the threshold. -/
theorem ratio_real_sub : (X : ℝ) / ((M : ℝ) - 1) < scale r X := by
  have hM := h.threshold_ge_two
  simpa only [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one] using h.ratio

/-- The quotient used in the guard on large prime factors in the finite theorem. -/
theorem nat_ratio : ((X / (M - 1) : ℕ) : ℝ) < scale r X :=
  Nat.cast_div_le.trans_lt h.ratio

theorem ratio_lt_macro : (X : ℝ) / ((M - 1 : ℕ) : ℝ) < macroMin a X :=
  h.ratio.trans h.scale_lt_macro

theorem nat_ratio_lt_macro : ((X / (M - 1) : ℕ) : ℝ) < macroMin a X :=
  h.nat_ratio.trans h.scale_lt_macro

theorem macro_pass {p : ℕ} (hp : macroMin a X ≤ (p : ℝ)) : X / (M - 1) < p := by
  exact_mod_cast h.nat_ratio_lt_macro.trans_le hp

/-- Directly accepts the two scaled natural height inequalities (`Catalog.Height`),
without importing that finite module. The reduced numerator is bounded, not merely `|c|`.
-/
theorem center_height {c : ℚ}
    (hc : c.den * (M - 1) ≤ X ∧ c.num.natAbs * (M - 1) ≤ X * X) :
    (c.den : ℝ) ≤ scale r X ∧ (c.num.natAbs : ℝ) ≤ (X : ℝ) * scale r X := by
  have hM := h.threshold_ge_two
  have hpos : 0 < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : (c.den : ℝ) * ((M - 1 : ℕ) : ℝ) ≤ X := by exact_mod_cast hc.1
  have hn : (c.num.natAbs : ℝ) * ((M - 1 : ℕ) : ℝ) ≤ (X : ℝ) * X := by exact_mod_cast hc.2
  refine ⟨((le_div_iff₀ hpos).mpr hd).trans h.ratio.le, ?_⟩
  calc
    _ ≤ ((X : ℝ) * X) / ((M - 1 : ℕ) : ℝ) := (le_div_iff₀ hpos).mpr hn
    _ = (X : ℝ) * ((X : ℝ) / ((M - 1 : ℕ) : ℝ)) := mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h.ratio.le (Nat.cast_nonneg X)

end Bounds
end
end Sec8.Room
