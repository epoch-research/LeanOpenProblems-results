import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Submission.Proof.Market20

/-! # Uniform Laplace-to-power bounds for the F0 tail

The threshold in `eventually_tail` depends only on `c, α, κ, K`, not on the row
length `n`, cutoff `y`, variance, tolerance or probability. All scale variables
are real. No independence or sieve input is used: `Laplace` is the interface to
the finite probabilistic estimate.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.FiscF0Aux5

open Filter

noncomputable section

abbrev varianceBound (w n y : ℝ) : ℝ :=
  4 * n * (1 + Real.log w) + 4 * n ^ 2 / y * (1 + Real.log w)

abbrev tilt (c α w n : ℝ) : ℝ := w ^ (min c α / 4) / n

abbrev Laplace (b W u P : ℝ) : Prop :=
  ∀ t ≥ (0 : ℝ), t * b ≤ 1 → Real.exp (t * u) * P ≤ 2 * Real.exp (t ^ 2 * W)

/-- Finite endpoint, retaining the factor `2` in the Laplace bound. -/
theorem finite_endpoint {w K t b W u P : ℝ} (hw : 0 < w) (ht : 0 ≤ t)
    (hb : t * b ≤ 1) (hW : t ^ 2 * W ≤ 1)
    (hu : Real.log 2 + 1 + K * Real.log w ≤ t * u) (h : Laplace b W u P) :
    P ≤ w ^ (-K) := by
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (t * u))).mp
  calc
    Real.exp (t * u) * P ≤ 2 * Real.exp (t ^ 2 * W) := h t ht hb
    _ = Real.exp (Real.log 2 + t ^ 2 * W) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    _ ≤ Real.exp (t * u + Real.log w * (-K)) := Real.exp_le_exp.mpr (by linarith only [hW, hu])
    _ = Real.exp (t * u) * w ^ (-K) := by rw [Real.exp_add, Real.rpow_def_of_pos hw]

/-- Only a single scalar comparison, independent of all row data, needs a limit. -/
private theorem eventually_log_budget {η A : ℝ} (hη : 0 < η) (hA : 0 ≤ A) :
    ∀ᶠ w : ℝ in atTop, A * (1 + Real.log w) ^ 2 ≤ w ^ η := by
  have h := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) hη).const_mul_left (4 * A)).bound
    (by norm_num : 0 < (1 : ℝ))
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (0 : ℝ)] with w hw hlog hw₀
  change ‖4 * A * Real.log w ^ (2 : ℝ)‖ ≤ 1 * ‖w ^ η‖ at hw
  rw [Real.rpow_two, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * A * Real.log w ^ 2),
    Real.norm_of_nonneg (Real.rpow_nonneg hw₀ η), one_mul] at hw
  calc
    _ ≤ A * (4 * (Real.log w) ^ 2) := mul_le_mul_of_nonneg_left (by
      nlinarith only [hlog, sq_nonneg (Real.log w - 1)]) hA
    _ = 4 * A * (Real.log w) ^ 2 := by ring
    _ ≤ _ := hw

private theorem two_quotients {a n y : ℝ} (hn : 0 < n) (hy : 0 < y)
    (han : 2 * a ≤ n) (hay : 2 * a ≤ y) : a / n + a / y ≤ 1 := by
  have half (d : ℝ) (hd : 0 < d) (ha : 2 * a ≤ d) : a / d ≤ 1 / 2 :=
    (div_le_iff₀ hd).mpr (by linarith only [ha])
  linarith only [half n hn han, half y hy hay]

/-- The explicit tilt is admissible, buys variance at most one, and pays the
full signal price. The eventual quantifier comes **before** every moving datum. -/
theorem eventually_tilt {c α κ K : ℝ} (hc : 0 < c) (hα : 0 < α) (hκ : 0 < κ)
    (hK : 0 ≤ K) :
    ∀ᶠ w : ℝ in atTop, 2 ≤ w ∧ ∀ n y W b u : ℝ,
      w ^ c ≤ n → w ^ α ≤ y → W ≤ varianceBound w n y → b ≤ 2 * (1 + n / y) →
      κ * n / (1 + Real.log w) ≤ u →
      let t := tilt c α w n
      0 ≤ t ∧ t * b ≤ 1 ∧ t ^ 2 * W ≤ 1 ∧ Real.log 2 + 1 + K * Real.log w ≤ t * u := by
  let η : ℝ := min c α / 4
  have hη : 0 < η := div_pos (lt_min hc hα) (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_log_budget hη (A := 8) (by norm_num),
    eventually_log_budget hη (A := (K + 2) / κ) (by positivity)] with w hw hsize hprice
  refine ⟨hw, ?_⟩
  intro n y W b u hn hy hW hb hu
  let x := w ^ η
  let L := 1 + Real.log w
  have hw₁ : 1 ≤ w := by linarith only [hw]
  have hw₀ : 0 < w := zero_lt_one.trans_le hw₁
  have hx : 0 < x := Real.rpow_pos_of_pos hw₀ η
  have hn₀ := (Real.rpow_pos_of_pos hw₀ c).trans_le hn
  have hy₀ := (Real.rpow_pos_of_pos hw₀ α).trans_le hy
  have hlog := Real.log_nonneg hw₁
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hlog]
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  change 8 * L ^ 2 ≤ x at hsize
  change (K + 2) / κ * L ^ 2 ≤ x at hprice
  have hxL : 8 * L ≤ x := by nlinarith only [hsize, mul_nonneg (sub_nonneg.mpr hL) hL₀.le]
  have hx₄ : 4 ≤ x := by linarith only [hxL, hL]
  have hx₁ : 1 ≤ x := by linarith only [hx₄]
  have hfour : x ^ 4 = w ^ min c α := calc
    x ^ 4 = w ^ (η * (4 : ℝ)) := (Real.rpow_mul_natCast hw₀.le η 4).symm
    _ = _ := by congr 1; dsimp [η]; ring
  have hxn : x ^ 4 ≤ n := hfour.trans_le
    ((Real.rpow_le_rpow_of_exponent_le hw₁ (min_le_left c α)).trans hn)
  have hxy : x ^ 4 ≤ y := hfour.trans_le
    ((Real.rpow_le_rpow_of_exponent_le hw₁ (min_le_right c α)).trans hy)
  have hc₄ : 2 * (2 * x) ≤ x ^ 4 := calc
    _ ≤ x ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hx₄ hx.le]
    _ ≤ x ^ 4 := pow_le_pow_right₀ hx₁ (by decide : 2 ≤ 4)
  have hv₄ : 2 * (4 * x ^ 2 * L) ≤ x ^ 4 := calc
    _ ≤ x ^ 3 := by nlinarith only [mul_le_mul_of_nonneg_right hxL (sq_nonneg x)]
    _ ≤ x ^ 4 := pow_le_pow_right₀ hx₁ (by decide : 3 ≤ 4)
  have ht := (div_pos hx hn₀).le
  change 0 ≤ x / n ∧ x / n * b ≤ 1 ∧ (x / n) ^ 2 * W ≤ 1 ∧ _ ≤ x / n * u
  refine ⟨ht, ?_, ?_, ?_⟩
  · calc
      _ ≤ x / n * (2 * (1 + n / y)) := mul_le_mul_of_nonneg_left hb ht
      _ = 2 * x / n + 2 * x / y := by field_simp [hn₀.ne', hy₀.ne']
      _ ≤ 1 := two_quotients hn₀ hy₀ (hc₄.trans hxn) (hc₄.trans hxy)
  · calc
      _ ≤ (x / n) ^ 2 * varianceBound w n y := mul_le_mul_of_nonneg_left hW (sq_nonneg _)
      _ = 4 * x ^ 2 * L / n + 4 * x ^ 2 * L / y := by
        dsimp [varianceBound, L]; field_simp [hn₀.ne', hy₀.ne']
      _ ≤ 1 := two_quotients hn₀ hy₀ (hv₄.trans hxn) (hv₄.trans hxy)
  · have hκx : (K + 2) * L ^ 2 ≤ κ * x := calc
      _ = κ * ((K + 2) / κ * L ^ 2) := by field_simp [hκ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hprice hκ.le
    have htwo : Real.log 2 ≤ (1 : ℝ) := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
    have hsignal : Real.log 2 + 1 + K * Real.log w ≤ (K + 2) * L := by
      dsimp [L]; linarith only [htwo, hK, hlog]
    calc
      _ ≤ κ * x / L := (le_div_iff₀ hL₀).mpr <| calc
        _ ≤ ((K + 2) * L) * L := mul_le_mul_of_nonneg_right hsignal hL₀.le
        _ = (K + 2) * L ^ 2 := by ring
        _ ≤ _ := hκx
      _ = x / n * (κ * n / L) := by field_simp [hn₀.ne', hL₀.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hu ht

/-- Uniform real-parameter power tail. No upper bound on `n` is necessary.
Even nonnegativity of `P` is not needed for this one-sided conclusion. -/
theorem eventually_tail {c α κ K : ℝ} (hc : 0 < c) (hα : 0 < α) (hκ : 0 < κ)
    (hK : 0 ≤ K) :
    ∀ᶠ w : ℝ in atTop, ∀ n y W b u P : ℝ,
      w ^ c ≤ n → w ^ α ≤ y → W ≤ varianceBound w n y → b ≤ 2 * (1 + n / y) →
      κ * n / (1 + Real.log w) ≤ u → Laplace b W u P → P ≤ w ^ (-K) := by
  filter_upwards [eventually_tilt hc hα hκ hK] with w hw
  intro n y W b u P hn hy hW hb hu h
  obtain ⟨ht, htb, htW, htu⟩ := hw.2 n y W b u hn hy hW hb hu
  exact finite_endpoint (by linarith only [hw.1]) ht htb htW htu h

/-- A density lower bound `V ≥ C / (1 + log w)` allows the customary tolerance
`κ * n * V`. A polynomially bounded multiplicity `m` is paid by using the
stronger tail exponent `K + T + 1`. In particular take `m = β * w ^ T`. -/
theorem eventually_density_weighted {c α κ C T K : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hκ : 0 < κ) (hC : 0 < C) (hT : 0 ≤ T) (hK : 0 ≤ K) (β : ℝ) :
    ∀ᶠ w : ℝ in atTop, ∀ n y W b V u P m : ℝ,
      w ^ c ≤ n → w ^ α ≤ y → W ≤ varianceBound w n y → b ≤ 2 * (1 + n / y) →
      C / (1 + Real.log w) ≤ V → κ * n * V ≤ u →
      0 ≤ P → Laplace b W u P → m ≤ β * w ^ T → m * P ≤ w ^ (-K) := by
  filter_upwards [eventually_tail hc hα (mul_pos hκ hC) (K := K + T + 1) (by linarith),
    eventually_ge_atTop (2 : ℝ), eventually_ge_atTop β] with w htail hw hβ
  intro n y W b V u P m hn hy hW hb hV hu hP h hm
  have hw₀ : 0 < w := by linarith only [hw]
  have hn₀ := (Real.rpow_nonneg hw₀.le c).trans hn
  have hu' : (κ * C) * n / (1 + Real.log w) ≤ u := calc
    _ = (κ * n) * (C / (1 + Real.log w)) := by ring
    _ ≤ κ * n * V := mul_le_mul_of_nonneg_left hV (mul_nonneg hκ.le hn₀)
    _ ≤ _ := hu
  have hp := htail n y W b u P hn hy hW hb hu' h
  have hwT := Real.rpow_nonneg hw₀.le T
  calc
    m * P ≤ (w * w ^ T) * P := mul_le_mul_of_nonneg_right
      (hm.trans (mul_le_mul_of_nonneg_right hβ hwT)) hP
    _ ≤ (w * w ^ T) * w ^ (-(K + T + 1)) := mul_le_mul_of_nonneg_left hp (mul_nonneg hw₀.le hwT)
    _ = w ^ ((1 : ℝ) + T + (-(K + T + 1))) := by rw [Real.rpow_add hw₀, Real.rpow_add hw₀, Real.rpow_one]
    _ = w ^ (-K) := by congr 1; ring

/-- Union-bound form: the row length, cutoff, density, variance, cap and
threshold may all vary with the index. Only the cardinality costs `β * w ^ T`. -/
theorem eventually_density_sum {ι : Type*} {c α κ C T K : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hκ : 0 < κ) (hC : 0 < C) (hT : 0 ≤ T) (hK : 0 ≤ K) (β : ℝ) :
    ∀ᶠ w : ℝ in atTop, ∀ (s : Finset ι) (P : ι → ℝ), (s.card : ℝ) ≤ β * w ^ T →
      (∀ i ∈ s, ∃ n y W b V u : ℝ,
        w ^ c ≤ n ∧ w ^ α ≤ y ∧ W ≤ varianceBound w n y ∧ b ≤ 2 * (1 + n / y) ∧
        C / (1 + Real.log w) ≤ V ∧ κ * n * V ≤ u ∧ 0 ≤ P i ∧ Laplace b W u (P i)) →
      (∑ i ∈ s, P i) ≤ w ^ (-K) := by
  filter_upwards [eventually_density_weighted hc hα hκ hC hT hK β, eventually_ge_atTop (0 : ℝ)]
    with w hw hw₀
  intro s P hs hP
  obtain rfl | hne := s.eq_empty_or_nonempty
  · simpa only [Finset.sum_empty] using Real.rpow_nonneg hw₀ (-K)
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast hne.card_pos
  apply (mul_le_mul_iff_right₀ hcard).mp
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i ∈ s, w ^ (-K) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨n, y, W, b, V, u, hn, hy, hW, hb, hV, hu, hpi, hlap⟩ := hP i hi
      exact hw n y W b V u (P i) (s.card : ℝ) hn hy hW hb hV hu hpi hlap hs
    _ = _ := by simp

end

end Erdos970.FiscF0Aux5
