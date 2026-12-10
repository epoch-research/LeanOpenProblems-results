import Submission.SlowBudget

/-! # Sequence budgets for the split-frame density bound

No law, word or atom is an input to this module. The logarithm is the scalar window loss at
`K = 10*N`. The bad-row term uses the original coefficient bound `B`, not the window loss.
`eventually_density_budgets` takes the exact power scales; `eventually_density_budgets_of_target`
also permits a requested reciprocal-slow accuracy chosen *after* the two density parameters.
-/

namespace Erdos773.SplitPSD
open Filter
noncomputable section

-- Not a second definition of the scalar extension: this notation expands to the raw number.
local notation "TV(" n "," b ")" => (10 * Real.log (20 * (n : ℝ) + 2) * b)

/-- Finite, separate numerical budgets for the single and four-slot comparisons. -/
structure DensityBudgets (N : ℕ) (A B : ℝ) (J L : ℕ) (E : ℝ) : Prop where
  single_error : TV(N,B)^2 * E ≤ 1 / (200 * A^2)
  four_error : TV(N,B)^4 * E + B^4 * (1 / (J : ℝ) + 16 / (L : ℝ)) ≤ 1 / (1000000 * A^4)

/-- Direct projection with the weaker denominator used by the finite comparison. -/
theorem DensityBudgets.four_error_80000 {N J L : ℕ} {A B E : ℝ} (h : DensityBudgets N A B J L E) :
    TV(N,B)^4 * E + B^4 * (1 / (J : ℝ) + 16 / (L : ℝ)) ≤ 1 / (80000 * A^4) := by
  apply h.four_error.trans
  calc _ = (1 / (1000000 : ℝ)) / A^4 := by ring
       _ ≤ (1 / (80000 : ℝ)) / A^4 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
       _ = _ := by ring

private theorem window_factor_ge_one (n : ℕ) : 1 ≤ 10 * Real.log (20 * (n : ℝ) + 2) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))
  have h' := Real.log_le_log (by norm_num : 0 < (2 : ℝ))
    (by linarith [n.cast_nonneg (α := ℝ)] : (2 : ℝ) ≤ 20 * n + 2)
  norm_num at h
  linarith

/-- One reciprocal accuracy suffices for both the atom and the bad-row errors. -/
def densityTarget (N : ℕ) (A B : ℝ) : ℝ := 2000000 * A^4 * TV(N,B)^4

/-- Finite payment rule: at most half the quartic budget is spent on each contribution.
No lower bound on `E` is needed since the estimates are one-sided. -/
theorem DensityBudgets.of_target {N J L : ℕ} {A B E : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (he : E ≤ 1 / densityTarget N A B)
    (hd : 1 / (J : ℝ) + 16 / (L : ℝ) ≤ 1 / densityTarget N A B) :
    DensityBudgets N A B J L E := by
  let R := TV(N,B)
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hBR : B ≤ R := le_mul_of_one_le_left hb (window_factor_ge_one N)
  have hR := hB.trans hBR
  have hr : 0 < R := zero_lt_one.trans_le hR
  have pay {w t : ℝ} (hw : 0 ≤ w) (hw' : w ≤ R^4) (ht : t ≤ 1 / densityTarget N A B) :
      w*t ≤ 1 / (2000000 * A^4) := calc
    w*t ≤ R^4 * (1 / (2000000 * A^4 * R^4)) :=
      (mul_le_mul_of_nonneg_left ht hw).trans (mul_le_mul_of_nonneg_right hw'
        (show 0 ≤ 1 / (2000000 * A^4 * R^4) by positivity))
    _ = _ := by field_simp
  constructor
  · apply (pay (sq_nonneg R) (pow_le_pow_right₀ hR (by decide : 2 ≤ 4)) he).trans
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hA (by decide : 2 ≤ 4)) (by positivity) (by norm_num)
  · calc _ ≤ 1 / (2000000 * A^4) + 1 / (2000000 * A^4) := add_le_add
           (pay (pow_nonneg hr.le _) le_rfl he) (pay (pow_nonneg hb _) (pow_le_pow_left₀ hb hBR 4) hd)
         _ = _ := by ring

/-- Absorb the quantitative finite bound (including the additive `2*R²*E` loss).
The quartic budget pays even this additive loss: `1 ≤ B ≤ R`. -/
theorem DensityBudgets.close {N J L : ℕ} {A B E q : ℝ} (h : DensityBudgets N A B J L E)
    (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hlower : 1 / (625 * A^4) - 2*TV(N,B)^2*E - TV(N,B)^4*E -
      B^4 * (1 / (J : ℝ) + 16 / (L : ℝ)) ≤ q) : 1 / (1000 * A^4) ≤ q := by
  have hr : 1 ≤ TV(N,B) := one_le_mul_of_one_le_of_one_le (window_factor_ge_one N) hB
  have hfour := h.four_error
  have hsingle : TV(N,B)^2 * E ≤ 1 / (1000000 * A^4) := by
    by_cases he : 0 ≤ E
    · calc _ ≤ TV(N,B)^4 * E := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by decide)) he
           _ ≤ _ := (le_add_of_nonneg_right (by positivity)).trans hfour
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge he)).trans (by positivity)
  have hmain : 1 / (1000 * A^4) ≤ 1 / (625 * A^4) - 3 * (1 / (1000000 * A^4)) := calc
    _ = (1 / (1000 : ℝ)) / A^4 := by ring
    _ ≤ (1 / 625 - 3 / 1000000) / A^4 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring
  linarith only [hmain, hsingle, hfour, hlower]

variable {N M J L : ℕ → ℕ} {A B U E : ℕ → ℝ}

/-- The actual shift, factor of ten, and coefficient bound in the scalar window TV are slow. -/
theorem slow_weightedTV (hN : Tendsto N atTop atTop) (hB : Slow N B) :
    Slow N (fun k => TV(N k,B k)) := by
  let g : ℕ → ℝ := fun k => 20 * (N k : ℝ) + 2
  have hn : Tendsto (fun k => (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hg : Tendsto g atTop atTop := tendsto_atTop_mono (fun k => by dsimp [g]; linarith [(N k).cast_nonneg (α := ℝ)]) hn
  have hlog : Slow N (fun k => Real.log (g k)) := by
    refine ⟨(Real.tendsto_log_atTop.comp hg).eventually_ge_atTop 1, ?_⟩
    intro ε hε
    have hh := half_pos hε
    filter_upwards [hg.eventually ((isLittleO_log_rpow_atTop hh).bound zero_lt_one),
      hn.eventually_ge_atTop 22] with k hk hn'
    have h0 : 0 ≤ g k := by dsimp [g]; positivity
    have hsq : g k ≤ (N k : ℝ)^2 := by
      dsimp [g]
      nlinarith only [hn', mul_nonneg ((N k).cast_nonneg (α := ℝ)) (sub_nonneg.mpr hn')]
    calc Real.log (g k) ≤ |Real.log (g k)| := le_abs_self _
         _ ≤ (g k)^(ε/2) := by simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)] using hk
         _ ≤ ((N k : ℝ)^2)^(ε/2) := Real.rpow_le_rpow h0 hsq hh.le
         _ = (N k : ℝ)^ε := by
           rw [← Real.rpow_natCast_mul ((N k).cast_nonneg (α := ℝ))]; congr 1; push_cast; ring
  exact ((Slow.const hN (by norm_num : (1:ℝ) ≤ 10)).mul hlog).mul hB

/-- A subpower reciprocal can be prescribed without a fixed-power decay hypothesis on `E`. -/
theorem slow_densityTarget (hN : Tendsto N atTop atTop) (hA : Slow N A) (hB : Slow N B) :
    Slow N (fun k => densityTarget (N k) (A k) (B k)) :=
  ((Slow.const hN (by norm_num : (1:ℝ) ≤ 2000000)).mul (hA.pow 4)).mul ((slow_weightedTV hN hB).pow 4)

/-- A polynomial saving survives an arbitrary slow multiplier and pays a prescribed slow target. -/
private theorem spend {T : ℕ → ℝ} (hN : Tendsto N atTop atTop) (hU : Slow N U) (hT : Slow N T)
    {σ : ℝ} (hσ : 0 < σ) : ∀ᶠ k in atTop, U k / (N k : ℝ)^σ ≤ 1 / T k := by
  have ht := ((hU.mul hT).tendsto_div_rpow hN hσ).eventually_lt_const zero_lt_one
  filter_upwards [ht, hT.pos] with k hk ht'
  rw [le_div_iff₀ ht', div_mul_eq_mul_div]
  exact hk.le

private theorem row_cost_le {m j l z : ℝ} (hz : 0 < z) (hm : z ≤ m) (hl : z ≤ l) (hr : 1 ≤ m/j) :
    1/j + 16/l ≤ (17 * (m/j))/z := by
  have h1 : 1/j = (m/j)/m := by rw [div_right_comm m j m, div_self (hz.trans_le hm).ne']
  calc 1/j + 16/l ≤ (m/j)/z + 16/z := by
         rw [h1]; exact add_le_add (div_le_div_of_nonneg_left (zero_le_one.trans hr) hz hm)
           (div_le_div_of_nonneg_left (by norm_num) hz hl)
       _ = (m/j + 16)/z := (add_div ..).symm
       _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hz.le

/-- General scales: `M` and `L` need only dominate some positive power of `N`, and the
inverse relative pool size `M/J` is slow. This pays the original bad-row cost for *any*
chosen reciprocal-slow target, without using exact equalities between the scales. -/
theorem eventually_row_cost_le_inv {T : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hJ : Slow N (fun k => (M k : ℝ) / (J k : ℝ))) (hT : Slow N T) {τ : ℝ} (hτ : 0 < τ)
    (hsize : ∀ᶠ k in atTop, (N k : ℝ)^τ ≤ M k ∧ (N k : ℝ)^τ ≤ L k) :
    ∀ᶠ k in atTop, 1 / (J k : ℝ) + 16 / (L k : ℝ) ≤ 1 / T k := by
  have hW := (Slow.const hN (by norm_num : (1:ℝ) ≤ 17)).mul hJ
  filter_upwards [spend hN hW hT hτ, hJ.one_le, hsize, hN.eventually_gt_atTop 0] with k hk hj hs hn
  exact (row_cost_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hs.1 hs.2 hj).trans hk

/-- After `A,B` are given, choose the slow target `densityTarget`; **every** error below its
reciprocal works. Thus an approximation rule at selectable subpower accuracy is enough. -/
theorem eventually_density_budgets_of_target (hN : Tendsto N atTop atTop) (hA : Slow N A)
    (hB : Slow N B) (hJ : Slow N (fun k => (M k : ℝ) / (J k : ℝ))) {τ : ℝ} (hτ : 0 < τ)
    (hsize : ∀ᶠ k in atTop, (N k : ℝ)^τ ≤ M k ∧ (N k : ℝ)^τ ≤ L k) :
    ∀ᶠ k in atTop, ∀ e : ℝ, e ≤ 1 / densityTarget (N k) (A k) (B k) →
      DensityBudgets (N k) (A k) (B k) (J k) (L k) e := by
  filter_upwards [hA.one_le, hB.one_le, eventually_row_cost_le_inv hN hJ (slow_densityTarget hN hA hB) hτ hsize]
    with k ha hb hd using fun _ he => DensityBudgets.of_target ha hb he hd

/-- Power saving up to arbitrary subpower loss. The exponents for the atom errors and the
scale lengths may be different; all bounds on errors and sizes need only be eventual. -/
theorem eventually_density_budgets_of_subpower (hN : Tendsto N atTop atTop) (hA : Slow N A)
    (hB : Slow N B) (hJ : Slow N (fun k => (M k : ℝ) / (J k : ℝ))) (hU : Slow N U)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hsize : ∀ᶠ k in atTop, (N k : ℝ)^τ ≤ M k ∧ (N k : ℝ)^τ ≤ L k)
    (he : ∀ᶠ k in atTop, E k ≤ U k * (N k : ℝ)^(-σ)) :
    ∀ᶠ k in atTop, DensityBudgets (N k) (A k) (B k) (J k) (L k) (E k) := by
  filter_upwards [eventually_density_budgets_of_target hN hA hB hJ hτ hsize,
    spend hN hU (slow_densityTarget hN hA hB) hσ, he] with k h hs he'
  rw [Real.rpow_neg ((N k).cast_nonneg (α := ℝ)), ← div_eq_mul_inv] at he'
  exact h _ (he'.trans hs)

/-- The favorable scales meet the general size conditions with exponent exactly `1/1000`. -/
theorem density_pow_sizes (m : ℕ) :
    ((m^1000 : ℕ) : ℝ)^(1/1000 : ℝ) ≤ m ∧ ((m^1000 : ℕ) : ℝ)^(1/1000 : ℝ) ≤ (m^999 : ℕ) := by
  have h : ((m^1000 : ℕ) : ℝ)^(1/1000 : ℝ) = m := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul m.cast_nonneg]; norm_num
  rw [h]
  have hpow (r : ℕ) (hr : r ≠ 0) : (m : ℝ) ≤ ((m^r : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.le_self_pow hr m)
  exact ⟨le_rfl, hpow 999 (by decide)⟩

/-- Exact-scale interface: `S=2*M*N, V=L` enter the finite law, not its error arithmetic.
No monotonicity of the scale or pointwise positivity of the sequences is assumed. -/
theorem eventually_density_budgets (hM : Tendsto M atTop atTop)
    (hA : Slow (fun k => M k^1000) A) (hB : Slow (fun k => M k^1000) B)
    (hJ : Slow (fun k => M k^1000) (fun k => (M k : ℝ) / (J k : ℝ))) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ k in atTop, DensityBudgets (M k^1000) (A k) (B k) (J k) (M k^999)
      (2 * ((M k^1000 : ℕ) : ℝ)^(-σ)) := by
  have hN : Tendsto (fun k => M k^1000) atTop atTop := (tendsto_pow_atTop (by decide)).comp hM
  exact eventually_density_budgets_of_subpower hN hA hB hJ (Slow.const hN (by norm_num : (1:ℝ) ≤ 2))
    hσ (by norm_num : 0 < (1/1000 : ℝ)) (Eventually.of_forall fun k => density_pow_sizes (M k))
    (Eventually.of_forall fun _ => le_rfl)

end
end Erdos773.SplitPSD
