import Mathlib

/-!
# Sequence limits for a trimmed nine-fold quotient

All data are scalar sequences. In particular, the estimates may start at different
indices, and neither the ambient order nor the quotient order has to be positive
at every index.
-/

namespace NonFano.QuotLimits

open Filter Topology

private theorem size_ratio {N S u : ℕ → ℝ}
    (hN : ∀ᶠ t in atTop, 0 < N t) (hu : Tendsto u atTop (𝓝 0))
    (hlo : ∀ᶠ t in atTop, 9 * S t ≤ N t)
    (hhi : ∀ᶠ t in atTop, N t ≤ 9 * S t + 219 * u t * N t) :
    Tendsto (fun t => S t / N t) atTop (𝓝 (1 / 9)) := by
  have lower : Tendsto (fun t => (1 - 219 * u t) / 9) atTop (𝓝 (1 / 9)) := by
    simpa using ((hu.const_mul 219).const_sub 1).div_const 9
  apply lower.squeeze' tendsto_const_nhds
  · filter_upwards [hN, hhi] with t ht h
    exact (le_div_iff₀ ht).2 (by linarith only [h])
  · filter_upwards [hN, hlo] with t ht h
    exact (div_le_iff₀ ht).2 (by linarith only [h])

/-- After division by `N * √N`, the full edge loss (including trimming) vanishes.
Indeed `9*S ≤ N` gives `9*N + 81*555*S ≤ 5004*N`. -/
private theorem edge_loss {N S g q u : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hu : Tendsto u atTop (𝓝 0))
    (hs : ∀ᶠ t in atTop, 9 * S t ≤ N t)
    (hlo : ∀ᶠ t in atTop, 81 * q t ≤ g t)
    (hhi : ∀ᶠ t in atTop, g t ≤ 81 * q t + 30000 * u t * N t * Real.sqrt (N t) +
      9 * N t + 81 * 555 * S t) :
    Tendsto (fun t => (g t - 81 * q t) / (N t * Real.sqrt (N t))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t => 5004 / Real.sqrt (N t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hN)
  have bound := (hu.const_mul 30000).add hlin
  simp only [mul_zero, zero_add] at bound
  apply squeeze_zero' _ _ bound
  · filter_upwards [hlo, hN.eventually_gt_atTop 0] with t h ht
    exact div_nonneg (sub_nonneg.mpr h) (mul_nonneg ht.le (Real.sqrt_nonneg _))
  · filter_upwards [hs, hhi, hN.eventually_gt_atTop 0] with t h₁ h₂ ht
    have hroot := Real.sqrt_pos.mpr ht
    calc
      _ ≤ (30000 * u t * N t * Real.sqrt (N t) + 5004 * N t) /
          (N t * Real.sqrt (N t)) :=
        div_le_div_of_nonneg_right (by linarith only [h₁, h₂]) (by positivity)
      _ = _ := by field_simp

/-- Transfer the order, edge density, and excess estimates to the trimmed quotient.
`n` and `s` are orders; all edge and excess counts are cast to `ℝ` before use.
Separate sign hypotheses on `u` and `eG` are unnecessary. -/
theorem quotient_limits {n s : ℕ → ℕ} {g q eG eQ u : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hu : Tendsto u atTop (𝓝 0))
    (hg : Tendsto (fun t => 2 * g t / ((n t : ℝ) * Real.sqrt (n t))) atTop (𝓝 3))
    (heG : Tendsto (fun t => eG t / (n t : ℝ)^2) atTop (𝓝 0))
    (hsize_lo : ∀ᶠ t in atTop, 9 * s t ≤ n t)
    (hsize_hi : ∀ᶠ t in atTop, (n t : ℝ) ≤ 9 * (s t : ℝ) + 219 * u t * n t)
    (hedge_lo : ∀ᶠ t in atTop, 81 * q t ≤ g t)
    (hedge_hi : ∀ᶠ t in atTop, g t ≤ 81 * q t + 30000 * u t * n t * Real.sqrt (n t) +
      9 * (n t : ℝ) + 81 * 555 * (s t : ℝ))
    (heQ₀ : ∀ᶠ t in atTop, 0 ≤ eQ t) (heQG : ∀ᶠ t in atTop, 729 * eQ t ≤ eG t) :
    Tendsto s atTop atTop ∧
      Tendsto (fun t => (s t : ℝ) / ((n t : ℝ) / 9)) atTop (𝓝 1) ∧
      Tendsto (fun t => 2 * q t / ((s t : ℝ) * Real.sqrt (s t))) atTop (𝓝 1) ∧
      Tendsto (fun t => eQ t / (s t : ℝ)^2) atTop (𝓝 0) := by
  let N (t : ℕ) : ℝ := n t
  let S (t : ℕ) : ℝ := s t
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_iff.mpr hn
  have hp := hN.eventually_gt_atTop 0
  have hs : ∀ᶠ t in atTop, 9 * S t ≤ N t := by
    filter_upwards [hsize_lo] with t h
    dsimp [N, S]; exact_mod_cast h
  have hR := size_ratio hp hu hs hsize_hi
  have hLoss := edge_loss hN hu hs hedge_lo hedge_hi
  have hq : Tendsto (fun t => 2 * q t / (N t * Real.sqrt (N t))) atTop (𝓝 (1 / 27)) := by
    have h := (hg.sub (hLoss.const_mul 2)).div_const 81
    norm_num at h
    exact h.congr fun t => by dsimp [N]; ring
  have hD : Tendsto (fun t => S t * Real.sqrt (S t) / (N t * Real.sqrt (N t)))
      atTop (𝓝 (1 / 27)) := by
    have h := hR.mul hR.sqrt
    norm_num [Real.sqrt_div] at h
    exact h.congr fun t => by
      rw [Real.sqrt_div (show 0 ≤ S t from Nat.cast_nonneg _), div_mul_div_comm]
  have hE : Tendsto (fun t => eQ t / N t ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ heG
    · filter_upwards [heQ₀] with t h using div_nonneg h (sq_nonneg _)
    · filter_upwards [heQ₀, heQG] with t h₁ h₂
      exact div_le_div_of_nonneg_right (by linarith only [h₁, h₂]) (sq_nonneg _)
  refine ⟨(tendsto_natCast_atTop_iff (R := ℝ)).mp ?_, ?_, ?_, ?_⟩
  · apply (hR.pos_mul_atTop (by norm_num) hN).congr'
    filter_upwards [hp] with t ht using div_mul_cancel₀ _ ht.ne'
  · have h := hR.mul_const 9
    norm_num at h
    exact h.congr fun t => by rw [div_div_eq_mul_div]; ring
  · have h := hq.div hD (by norm_num)
    norm_num at h
    apply h.congr'
    filter_upwards [hp] with t ht
    exact div_div_div_cancel_right₀ (mul_pos ht (Real.sqrt_pos.mpr ht)).ne' _ _
  · have hD₂ : Tendsto (fun t => S t ^ 2 / N t ^ 2) atTop (𝓝 ((1 / 9 : ℝ)^2)) := by
      simpa only [div_pow] using hR.pow 2
    have h := hE.div hD₂ (by norm_num)
    simp only [zero_div] at h
    apply h.congr'
    filter_upwards [hp] with t ht
    exact div_div_div_cancel_right₀ (pow_pos ht 2).ne' _ _

/-- A single positive scale for two normalized errors (e.g. degree variance and
failure mass divided by `n²`). The cubic and quadratic budgets hold eventually;
positivity and the cap hold everywhere, even if both errors vanish identically. -/
theorem exists_error_scale {v m : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (hm : Tendsto m atTop (𝓝 0)) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ (∀ t, 0 < u t ∧ u t ≤ 1 / 16) ∧
      ∀ᶠ t in atTop, v t ≤ 9 * u t ^ 3 ∧ m t ≤ 9 * u t ^ 2 := by
  let x (t : ℕ) := max (max (v t) (m t)) (1 / ((t : ℝ) + 1))
  have hx (t : ℕ) : 0 < x t :=
    lt_of_lt_of_le (by positivity : 0 < 1 / ((t : ℝ) + 1)) (le_max_right _ _)
  have hx0 : Tendsto x atTop (𝓝 0) := by
    simpa only [max_self] using (hv.max hm).max tendsto_one_div_add_atTop_nhds_zero_nat
  let r (t : ℕ) := Real.sqrt (Real.sqrt (x t))
  have hr (t : ℕ) : 0 < r t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hx t))
  have hr0 : Tendsto r atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hx0.sqrt.sqrt
  have hcap : ∀ᶠ t in atTop, r t < 1 / 16 := hr0.eventually_lt_const (by norm_num)
  let u (t : ℕ) := min (1 / 16) (r t)
  refine ⟨u, hr0.congr' (hcap.mono fun t ht => (min_eq_right ht.le).symm),
    fun t => ⟨lt_min (by norm_num) (hr t), min_le_left _ _⟩, ?_⟩
  filter_upwards [hcap] with t ht
  simp only [u, min_eq_right ht.le]
  have hfour : r t ^ 4 = x t := by
    dsimp only [r]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (hx t).le]
  have budget (p : ℕ) (hp : p ≤ 4) : x t ≤ 9 * r t ^ p := calc
    x t = r t ^ 4 := hfour.symm
    _ ≤ r t ^ p := pow_le_pow_of_le_one (hr t).le (by linarith only [ht]) hp
    _ ≤ _ := by linarith only [pow_nonneg (hr t).le p]
  have hvm : max (v t) (m t) ≤ x t := le_max_left _ _
  exact ⟨(le_max_left _ _).trans (hvm.trans (budget 3 (by decide))),
    (le_max_right _ _).trans (hvm.trans (budget 2 (by decide)))⟩

end NonFano.QuotLimits
