import Submission.Proof713.Seq713

/-! # A power law forces large extremal density at the midpoint orders

At `n = 2 * 4^k`, the finite-field construction gives normalized density at
least `√2 - √2 / 2^k`. Under a power-law equivalent the normalized extremal
function is equivalent to `2c * n^(α - 3 / 2)`. The peaks exclude `α < 3/2`
and force `2c ≥ √2` if `α = 3/2`; for `α > 3/2` the density diverges. Hence
the same asymptotic lower bound holds at the intermediate orders `4 * 4^k`.
-/

namespace Erdos713.AliasMidpoint
open Asymptotics Filter SimpleGraph
open scoped Topology

private noncomputable def density (n : ℕ) : ℝ :=
  2 * (extremalNumber n Alias.HFin : ℝ) / ((n : ℝ) * Real.sqrt n)

private lemma orders_tendsto (m : ℕ) (hm : 0 < m) :
    Tendsto (fun k : ℕ ↦ m * 4^k) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left (4^k) hm)
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ)))

/-- The exact finite-field bound in the normalization `2 ex(n)/(n √n)`. -/
private lemma peak_lower (k : ℕ) :
    Real.sqrt 2 - Real.sqrt 2 / (2 : ℝ)^k ≤ density (2 * 4^k) := by
  have hroot : Real.sqrt ((2 * 4^k : ℕ) : ℝ) = Real.sqrt 2 * (2 : ℝ)^k := by
    push_cast
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    congr 1
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [sq, ← mul_pow]
    norm_num
  rw [density, le_div_iff₀ (by positivity), hroot]
  calc
    _ = ((2 * 4^k : ℕ) : ℝ) * (Real.sqrt 2)^2 * ((2 : ℝ)^k - 1) := by
      field_simp
    _ = ((2 * 4^k : ℕ) : ℝ) * 2 * ((2 : ℝ)^k - 1) := by
      rw [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    _ ≤ _ := by
      have h := (Nat.cast_le (α := ℝ)).mpr (Alias.lower_fin k)
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (Nat.one_le_pow k 2 (by decide)),
        Nat.cast_pow, Nat.cast_one] using h

/-- Any finite limit of the full normalized sequence dominates the limit of the peak bounds. -/
private lemma sqrt_le_limit {b : ℝ} (hb : Tendsto density atTop (𝓝 b)) : Real.sqrt 2 ≤ b := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))
  have hlim : Tendsto (fun k : ℕ ↦ Real.sqrt 2 - Real.sqrt 2 / (2 : ℝ)^k) atTop
      (𝓝 (Real.sqrt 2)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := Real.sqrt 2)).sub
        ((tendsto_const_nhds (x := Real.sqrt 2)).div_atTop hp)
  exact le_of_tendsto_of_tendsto' hlim (hb.comp (orders_tendsto 2 (by decide))) peak_lower

/-- If the extremal number admits a power-law equivalent with positive coefficient,
its normalized density at the midpoint orders is eventually above every `a < √2`. -/
theorem lower_of_equivalent {α c : ℝ} (hc : 0 < c)
    (h : Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n Alias.HFin : ℝ))
      (fun n : ℕ ↦ c * (n : ℝ)^α)) :
    ∀ a : ℝ, a < Real.sqrt 2 → ∀ᶠ k : ℕ in atTop,
      a < 2 * (extremalNumber (4 * 4^k) Alias.HFin : ℝ) /
        (((4 * 4^k : ℕ) : ℝ) * Real.sqrt ((4 * 4^k : ℕ) : ℝ)) := by
  have hn : IsEquivalent atTop density (fun n : ℕ ↦ 2 * c * (n : ℝ)^(α - 3 / 2)) := by
    have h' := ((IsEquivalent.refl (u := fun _ : ℕ ↦ (2 : ℝ))).mul h).div
      (IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ) * Real.sqrt n))
    apply h'.congr_right
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hpos
    have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hpos
    have hden : (n : ℝ)^(3 / 2 : ℝ) = n * Real.sqrt n := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    change 2 * (c * (n : ℝ)^α) / ((n : ℝ) * Real.sqrt n) = 2 * c * (n : ℝ)^(α - 3 / 2)
    rw [Real.rpow_sub hx, hden]
    ring
  intro a ha
  suffices hall : ∀ᶠ n : ℕ in atTop, a < density n from
    (orders_tendsto 4 (by decide)).eventually hall
  rcases lt_trichotomy α (3 / 2) with hlt | heq | hgt
  · have hneg := (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    have hz : Tendsto density atTop (𝓝 0) := hn.symm.tendsto_nhds (by
      simpa only [Function.comp_apply, neg_sub, mul_zero] using hneg.const_mul (2 * c))
    exact False.elim ((not_le_of_gt (by positivity : 0 < Real.sqrt 2)) (sqrt_le_limit hz))
  · have hlim : Tendsto density atTop (𝓝 (2 * c)) := hn.symm.tendsto_nhds (by
      simp only [heq, sub_self, Real.rpow_zero, mul_one]
      exact tendsto_const_nhds)
    exact hlim.eventually_const_lt (ha.trans_le (sqrt_le_limit hlim))
  · have hpos := (tendsto_rpow_atTop (sub_pos.mpr hgt)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (hn.symm.tendsto_atTop (hpos.const_mul_atTop (by positivity : 0 < 2 * c))).eventually_gt_atTop a

end Erdos713.AliasMidpoint
