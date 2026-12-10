import Mathlib

/-!
# Analytic endpoints for the non-Fano peak/valley argument

`powerParameters_of_peak` identifies a putative power equivalent from a single peak
sequence; `tendsto_powerRatio_of_peak` transfers its coefficient to all orders. A
one-sided upper bound is only needed to *prove* the peak limit, not to use it.
`eventually_not_powerWindow` is the separate arithmetic obstruction for the Latin
order. The two ingredients are joined in `no_powerEquivalent_of_latin_rigidity`.
-/

namespace NonFano.FinalAnalysis

open Filter Asymptotics Topology

variable {ι : Type*} {l : Filter ι}

/-- Divide in `ℝ` (both the count and the order are natural numbers). -/
noncomputable abbrev powerRatio (f : ℕ → ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  (f n : ℝ) / (n : ℝ) ^ β

/-- A normalized limit is an additive little-o estimate, also for coefficient zero.
The scale only needs to be nonzero *eventually*. -/
theorem tendsto_div_iff_sub_isLittleO {u d : ι → ℝ} {C : ℝ}
    (hd : ∀ᶠ j in l, d j ≠ 0) :
    Tendsto (fun j => u j / d j) l (𝓝 C) ↔ (fun j => u j - C * d j) =o[l] d := by
  rw [isLittleO_iff_tendsto' (hd.mono fun j hj h => (hj h).elim)]
  have h : (fun j => (u j - C * d j) / d j) =ᶠ[l] fun j => u j / d j - C :=
    hd.mono fun j hj => by simp only [sub_div, mul_div_cancel_right₀ _ hj]
  rw [tendsto_congr' h, tendsto_sub_nhds_zero_iff]

/-- Removing a nonzero constant from the denominator of the ratio-to-one criterion. -/
theorem isEquivalent_const_mul_iff_tendsto_div {u d : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hd : ∀ᶠ j in l, d j ≠ 0) :
    (u ~[l] fun j => c * d j) ↔ Tendsto (fun j => u j / d j) l (𝓝 c) := by
  have hcd : ∀ᶠ j in l, c * d j ≠ 0 := hd.mono fun _ hj => mul_ne_zero hc hj
  rw [isEquivalent_iff_tendsto_one hcd]
  change Tendsto (fun j => u j / (c * d j)) l (𝓝 1) ↔ _
  simp_rw [mul_comm c (d _), div_mul_eq_div_div]
  constructor
  · intro h
    simpa only [div_mul_cancel₀ _ hc, one_mul] using h.mul_const c
  · intro h
    simpa only [div_self hc] using h.div_const c

/-- Cofinality takes care of the possible zero order for *any* real exponent. -/
theorem eventually_rpow_ne_zero {N : ι → ℕ} (hN : Tendsto N l atTop) (β : ℝ) :
    ∀ᶠ j in l, (N j : ℝ) ^ β ≠ 0 := by
  filter_upwards [hN.eventually_gt_atTop 0] with j hj
  exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj) _).ne'

theorem powerRatio_tendsto_iff_sub_isLittleO {f : ℕ → ℕ} {N : ι → ℕ} {β C : ℝ}
    (hN : Tendsto N l atTop) :
    Tendsto (fun j => powerRatio f β (N j)) l (𝓝 C) ↔
      (fun j => (f (N j) : ℝ) - C * (N j : ℝ) ^ β) =o[l] (fun j => (N j : ℝ) ^ β) :=
  tendsto_div_iff_sub_isLittleO (eventually_rpow_ne_zero hN β)

theorem isEquivalent_power_iff {f : ℕ → ℕ} {α c : ℝ} (hc : c ≠ 0) :
    ((fun n => (f n : ℝ)) ~[atTop] fun n => c * (n : ℝ) ^ α) ↔
      Tendsto (powerRatio f α) atTop (𝓝 c) :=
  isEquivalent_const_mul_iff_tendsto_div hc (eventually_rpow_ne_zero tendsto_id α)

/-- Obtain the peak limit from a global `C n^β + o(n^β)` upper bound and an
asymptotically matching normalized construction along the peak orders. -/
theorem tendsto_powerRatio_of_upper_of_peak_lower {f : ℕ → ℕ} {N : ι → ℕ} {β C : ℝ}
    {E : ℕ → ℝ} {lower : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : E =o[atTop] (fun n : ℕ => (n : ℝ) ^ β))
    (hu : ∀ᶠ n in atTop, (f n : ℝ) ≤ C * (n : ℝ) ^ β + E n)
    (hl : ∀ᶠ j in l, lower j ≤ powerRatio f β (N j)) (hlo : Tendsto lower l (𝓝 C)) :
    Tendsto (fun j => powerRatio f β (N j)) l (𝓝 C) := by
  have hU : Tendsto (fun n : ℕ => (C * (n : ℝ) ^ β + E n) / (n : ℝ) ^ β) atTop (𝓝 C) :=
    (tendsto_div_iff_sub_isLittleO (eventually_rpow_ne_zero tendsto_id β)).2 (by simpa using hE)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (hU.comp hN) hl
  filter_upwards [hN.eventually hu] with j hj
  exact div_le_div_of_nonneg_right hj (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Increasing the exponent strictly kills any finite normalized limit. -/
theorem tendsto_div_rpow_zero_of_lt {x u : ι → ℝ} {a b A : ℝ} (hx : Tendsto x l atTop)
    (hab : a < b) (hu : Tendsto (fun j => u j / x j ^ a) l (𝓝 A)) :
    Tendsto (fun j => u j / x j ^ b) l (𝓝 0) := by
  have hg : Tendsto (fun j => x j ^ (b - a)) l atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp hx
  apply (hu.div_atTop hg).congr'
  filter_upwards [hx.eventually_gt_atTop 0] with j hj
  simp only [div_div, ← Real.rpow_add hj, add_sub_cancel]

/-- A positive finite peak coefficient pins down both parameters of every positive
power equivalent. Use `β = (3 : ℝ) / 2` for the non-Fano application. -/
theorem powerParameters_of_peak [l.NeBot] {f : ℕ → ℕ} {N : ι → ℕ} {α β c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hN : Tendsto N l atTop)
    (hpeak : Tendsto (fun j => powerRatio f β (N j)) l (𝓝 C))
    (heq : (fun n => (f n : ℝ)) ~[atTop] fun n => c * (n : ℝ) ^ α) : α = β ∧ c = C := by
  have hfit : Tendsto (fun j => (f (N j) : ℝ) / (N j : ℝ) ^ α) l (𝓝 c) :=
    ((isEquivalent_power_iff hc.ne').1 heq).comp hN
  have hx : Tendsto (fun j => (N j : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  rcases lt_trichotomy α β with h | rfl | h
  · exact (hC.ne' (tendsto_nhds_unique hpeak (tendsto_div_rpow_zero_of_lt hx h hfit))).elim
  · exact ⟨rfl, tendsto_nhds_unique hfit hpeak⟩
  · exact (hc.ne' (tendsto_nhds_unique hfit (tendsto_div_rpow_zero_of_lt hx h hpeak))).elim

/-- In particular the normalized ratio tends to `C` on the whole tail. Compose with
`hV : Tendsto V l' atTop` to obtain the same limit on *any* valley sequence. -/
theorem tendsto_powerRatio_of_peak [l.NeBot] {f : ℕ → ℕ} {N : ι → ℕ} {α β c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hN : Tendsto N l atTop)
    (hpeak : Tendsto (fun j => powerRatio f β (N j)) l (𝓝 C))
    (heq : (fun n => (f n : ℝ)) ~[atTop] fun n => c * (n : ℝ) ^ α) :
    Tendsto (powerRatio f β) atTop (𝓝 C) := by
  obtain ⟨rfl, rfl⟩ := powerParameters_of_peak hc hC hN hpeak heq
  exact (isEquivalent_power_iff hc.ne').1 heq

/-- Concrete projective-plane peak orders, including the lower-order terms. -/
def peakOrder (k j : ℕ) : ℕ := k * (4 ^ j + 2 ^ j + 1)

/-- Halfway orders on the base-four scale. -/
def valleyOrder (k j : ℕ) : ℕ := 2 * k * 4 ^ j

theorem tendsto_peakOrder {k : ℕ} (hk : 0 < k) : Tendsto (peakOrder k) atTop atTop := by
  apply tendsto_atTop_mono (f := fun j : ℕ => 4 ^ j) _
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ)))
  intro j
  calc
    4 ^ j ≤ 4 ^ j + 2 ^ j + 1 := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    _ ≤ peakOrder k j := Nat.le_mul_of_pos_left _ hk

theorem tendsto_valleyOrder {k : ℕ} (hk : 0 < k) : Tendsto (valleyOrder k) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left (4 ^ j) (by omega : 0 < 2 * k))
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ)))

/-- In the concrete peak/valley setting, every power fit forces saturation on the valley. -/
theorem tendsto_valley_of_powerEquivalent {f : ℕ → ℕ} {k : ℕ} {α c C : ℝ}
    (hk : 0 < k) (hc : 0 < c) (hC : 0 < C)
    (hpeak : Tendsto (fun j => powerRatio f (3 / 2) (peakOrder k j)) atTop (𝓝 C))
    (heq : (fun n => (f n : ℝ)) ~[atTop] fun n => c * (n : ℝ) ^ α) :
    Tendsto (fun j => powerRatio f (3 / 2) (valleyOrder k j)) atTop (𝓝 C) :=
  (tendsto_powerRatio_of_peak hc hC (tendsto_peakOrder hk) hpeak heq).comp (tendsto_valleyOrder hk)

/-- Exact natural-number output of `NonFano.Latin.power_window`, without importing
the combinatorial theorem. -/
abbrev PowerWindow (q : ℕ) : Prop := ∃ i : ℕ, 4 * q ≤ 5 * 2 ^ i ∧ 4 * 2 ^ i ≤ 5 * q

/-- The window lies strictly between consecutive powers: rule out `i ≤ j` and `i ≥ j+1`. -/
theorem not_powerWindow_of_gap {q j : ℕ} (hlo : 5 * 2 ^ j < 4 * q) (hhi : 5 * q < 8 * 2 ^ j) :
    ¬ PowerWindow q := by
  rintro ⟨i, hi, hi'⟩
  rcases le_or_gt i j with hij | hji
  · have h : (2 : ℕ) ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hij
    omega
  · have h : (2 : ℕ) ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hji
    rw [pow_succ] at h
    omega

/-- Any limiting ratio in the *open* gap `(5/4, 8/5)` rules out the Latin window
eventually. The base exponent `J t` need not equal `t`: this works after subselection. -/
theorem eventually_not_powerWindow {q J : ι → ℕ} {r : ℝ} (hlo : 5 / 4 < r) (hhi : r < 8 / 5)
    (hq : Tendsto (fun t => (q t : ℝ) / (2 : ℝ) ^ J t) l (𝓝 r)) :
    ∀ᶠ t in l, ¬ PowerWindow (q t) := by
  filter_upwards [hq.eventually (lt_mem_nhds hlo), hq.eventually (gt_mem_nhds hhi)] with t hl hu
  have hd : 0 < (2 : ℝ) ^ J t := by positivity
  have hl' : (5 : ℝ) * 2 ^ J t < 4 * (q t : ℝ) := by linarith [(lt_div_iff₀ hd).mp hl]
  have hu' : (5 : ℝ) * (q t : ℝ) < 8 * 2 ^ J t := by linarith [(div_lt_iff₀ hd).mp hu]
  exact not_powerWindow_of_gap (j := J t) (by exact_mod_cast hl') (by exact_mod_cast hu')

/-- Scaled gaps: if `r / 2^m` is in the same open interval, use exponent `J t + m`. -/
theorem eventually_not_powerWindow_scaled {q J : ι → ℕ} {r : ℝ} (m : ℕ)
    (hlo : 5 / 4 < r / 2 ^ m) (hhi : r / 2 ^ m < 8 / 5)
    (hq : Tendsto (fun t => (q t : ℝ) / (2 : ℝ) ^ J t) l (𝓝 r)) :
    ∀ᶠ t in l, ¬ PowerWindow (q t) := by
  apply eventually_not_powerWindow (J := fun t => J t + m) hlo hhi
  simpa only [pow_add, div_div] using hq.div_const (2 ^ m)

/-- The valley coefficient is strictly inside the gap; this uses no approximation to `√2`. -/
theorem sqrt_two_mem_gap : (5 : ℝ) / 4 < Real.sqrt 2 ∧ Real.sqrt 2 < 8 / 5 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- Direct contradiction interface for a (possibly extracted) sequence of Latin orders. -/
theorem not_eventually_powerWindow_of_sqrt_two [l.NeBot] {q J : ι → ℕ}
    (hq : Tendsto (fun t => (q t : ℝ) / (2 : ℝ) ^ J t) l (𝓝 (Real.sqrt 2))) :
    ¬ ∀ᶠ t in l, PowerWindow (q t) := by
  intro hw
  exact (not_frequently.mpr (eventually_not_powerWindow sqrt_two_mem_gap.1 sqrt_two_mem_gap.2 hq))
    hw.frequently

/-- Square-order input from a quotient: taking nonnegative square roots changes
`q² / 4^J → R` into `q / 2^J → √R`. -/
theorem tendsto_div_two_pow_of_sq {q J : ι → ℕ} {R : ℝ}
    (hq : Tendsto (fun t => (q t : ℝ) ^ 2 / (4 : ℝ) ^ J t) l (𝓝 R)) :
    Tendsto (fun t => (q t : ℝ) / (2 : ℝ) ^ J t) l (𝓝 (Real.sqrt R)) := by
  apply hq.sqrt.congr
  intro t
  have h4 : (4 : ℝ) ^ J t = ((2 : ℝ) ^ J t) ^ 2 := by rw [sq, ← mul_pow]; norm_num
  rw [h4, ← div_pow, Real.sqrt_sq (by positivity)]

/-- Keep the intermediate quotient order `s` separate: `q² / s → 1` and
`s / 4^J → R > 0` suffice. No side condition at individual zero orders is required. -/
theorem tendsto_div_two_pow_of_quotient {q s J : ι → ℕ} {R : ℝ} (hR : 0 < R)
    (hs : Tendsto (fun t => (s t : ℝ) / (4 : ℝ) ^ J t) l (𝓝 R))
    (hq : Tendsto (fun t => (q t : ℝ) ^ 2 / (s t : ℝ)) l (𝓝 1)) :
    Tendsto (fun t => (q t : ℝ) / (2 : ℝ) ^ J t) l (𝓝 (Real.sqrt R)) := by
  have hn : ∀ᶠ t in l, (s t : ℝ) ≠ 0 := (hs.eventually_ne hR.ne').mono fun t ht h =>
    ht (by simp [h])
  apply tendsto_div_two_pow_of_sq
  simpa only [one_mul] using (hq.mul hs).congr' (hn.mono fun _ h => div_mul_div_cancel₀ h)

/-- General gluing lemma: a cofinal valley where the peak limit fails precludes any
positive power equivalent. No restriction on the putative exponent is necessary. -/
theorem no_powerEquivalent_of_peak_valley [l.NeBot] {κ : Type*} {g : Filter κ}
    {f : ℕ → ℕ} {N : ι → ℕ} {V : κ → ℕ} {β C : ℝ} (hC : 0 < C) (hN : Tendsto N l atTop)
    (hpeak : Tendsto (fun j => powerRatio f β (N j)) l (𝓝 C)) (hV : Tendsto V g atTop)
    (hvalley : ¬ Tendsto (fun t => powerRatio f β (V t)) g (𝓝 C)) :
    ¬ ∃ α c : ℝ, 0 < c ∧ ((fun n => (f n : ℝ)) ~[atTop] fun n => c * (n : ℝ) ^ α) := by
  rintro ⟨α, c, hc, heq⟩
  exact hvalley ((tendsto_powerRatio_of_peak hc hC hN hpeak heq).comp hV)

/-- Concrete analytic endpoint. The graph-theoretic input `hrigid` only concerns
*saturation* on `2*k*4^j`. It may return witnesses on a subsequence of exponents `J`.
Once the peak limit is given, no additional all-orders bound or valley gap size is needed. -/
theorem no_powerEquivalent_of_latin_rigidity {f : ℕ → ℕ} {k : ℕ} {C : ℝ} (hk : 0 < k) (hC : 0 < C)
    (hpeak : Tendsto (fun j => powerRatio f (3 / 2) (peakOrder k j)) atTop (𝓝 C))
    (hrigid : Tendsto (fun j => powerRatio f (3 / 2) (valleyOrder k j)) atTop (𝓝 C) →
      ∃ q J : ℕ → ℕ, Tendsto (fun t => (q t : ℝ) / (2 : ℝ) ^ J t) atTop (𝓝 (Real.sqrt 2)) ∧
        ∀ᶠ t in atTop, PowerWindow (q t)) :
    ¬ ∃ α c : ℝ, 0 < c ∧ ((fun n => (f n : ℝ)) ~[atTop] fun n => c * (n : ℝ) ^ α) := by
  apply no_powerEquivalent_of_peak_valley hC (tendsto_peakOrder hk) hpeak (tendsto_valleyOrder hk)
  intro hv
  obtain ⟨q, J, hq, hw⟩ := hrigid hv
  exact not_eventually_powerWindow_of_sqrt_two hq hw

end NonFano.FinalAnalysis
