import FormalConjecturesUtil
import Mathlib

/-! From an exact power/log lower bound to the eventual exponent form. -/
namespace Erdos773Asymptotics

open Filter Asymptotics

/-- A fixed positive power-log lower bound gives all weaker eventual powers. -/
theorem power_log_absorption (F : ℕ → ℝ) (a b c : ℝ) (hc : 0 < c)
    (hF : ∀ᶠ N : ℕ in atTop,
      c * (N : ℝ) ^ a / Real.log (N : ℝ) ^ b ≤ F N) :
    ∀ ε : ℝ, 1 - a < ε → ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - ε) ≤ F N := by
  intro ε hε
  let δ := a - (1 - ε)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsmallReal : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ b‖ ≤ c * ‖x ^ δ‖ :=
    (isLittleO_log_rpow_rpow_atTop b hδ).bound hc
  have hsmall : ∀ᶠ N : ℕ in atTop,
      ‖Real.log (N : ℝ) ^ b‖ ≤ c * ‖(N : ℝ) ^ δ‖ :=
    tendsto_natCast_atTop_atTop.eventually hsmallReal
  filter_upwards [hF, hsmall, eventually_ge_atTop (3 : ℕ)] with N hN hlog h3
  have hx : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlpos : 0 < Real.log (N : ℝ) := Real.log_pos hx1
  have hLpos : 0 < Real.log (N : ℝ) ^ b := Real.rpow_pos_of_pos hlpos b
  have hpowpos : 0 < (N : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hx _
  have hdpos : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hx δ
  have hsmall' : Real.log (N : ℝ) ^ b ≤ c * (N : ℝ) ^ δ := by
    simpa [Real.norm_eq_abs, abs_of_pos hLpos, abs_of_pos hdpos] using hlog
  have hpow : (N : ℝ) ^ a = (N : ℝ) ^ (1 - ε) * (N : ℝ) ^ δ := by
    rw [← Real.rpow_add hx]
    congr 1
    dsimp [δ]
    ring
  have hprod : (N : ℝ) ^ (1 - ε) * Real.log (N : ℝ) ^ b ≤
      c * (N : ℝ) ^ a := by
    calc
      (N : ℝ) ^ (1 - ε) * Real.log (N : ℝ) ^ b ≤
          (N : ℝ) ^ (1 - ε) * (c * (N : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left hsmall' hpowpos.le
      _ = c * (N : ℝ) ^ a := by rw [hpow]; ring
  exact ((le_div_iff₀ hLpos).mpr hprod).trans hN

/-- Specialization to the finite maximum and exponent `2/3`. -/
theorem erdos_773_of_power_log_bound (b c : ℝ) (hc : 0 < c)
    (hF : ∀ᶠ N : ℕ in atTop,
      c * (N : ℝ) ^ (2 / 3 : ℝ) / Real.log (N : ℝ) ^ b ≤
        (Finset.maxSidonSubsetCard
          (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ)) :
    ∀ ε : ℝ, (1 / 3 : ℝ) < ε → ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard
          (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
  intro ε hε
  exact power_log_absorption _ (2 / 3) b c hc hF ε (by linarith)

/-- Turn the exact finite `32qF ≥ 7N` bound into a real power/log bound. -/
theorem exact_quantitative_to_power_log (f : ℕ → ℕ)
    (hF : ∀ᶠ N : ℕ in atTop, ∃ q : ℕ,
      q ≤ Nat.nthRoot 3 (N * (1 + Nat.log 2 N)) + 1 ∧
      7 * N ≤ 32 * q * f N) :
    ∀ᶠ N : ℕ in atTop,
      (7 / 128 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) /
        (Real.log (N : ℝ)) ^ (1 / 3 : ℝ) ≤ f N := by
  have hlog : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hF, hlog, eventually_ge_atTop (1 : ℕ)] with N hN hlogN hN1
  obtain ⟨q, hq, hcount⟩ := hN
  let L : ℕ := 1 + Nat.log 2 N
  let r : ℕ := Nat.nthRoot 3 (N * L)
  let x : ℝ := N
  let y : ℝ := Real.log x
  let R : ℝ := x ^ (1 / 3 : ℝ)
  let T : ℝ := y ^ (1 / 3 : ℝ)
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hN1
  have hx0 : 0 < x := by linarith
  have hy1 : 1 ≤ y := hlogN
  have hy0 : 0 < y := by linarith
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have htwo0 : 0 < Real.log 2 := by linarith
  have hlog2 : (Nat.log 2 N : ℝ) ≤ y / Real.log 2 := by
    simpa [Nat.log2_eq_log_two, Real.logb, x, y] using Real.log2_le_logb N
  have hprod : (Nat.log 2 N : ℝ) * Real.log 2 ≤ y := (le_div_iff₀ htwo0).mp hlog2
  have hnonneg : 0 ≤ (Nat.log 2 N : ℝ) := by positivity
  have hposprod := mul_nonneg hnonneg (show 0 ≤ Real.log 2 - 1 / 2 by linarith)
  have hLbound : (L : ℝ) ≤ 4 * y := by
    dsimp [L]
    push_cast
    nlinarith
  have hbase : 1 ≤ x * (L : ℝ) := by nlinarith
  have hrpos : 1 ≤ (x * (L : ℝ)) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow hbase (by norm_num)
  have hrpow_nat : (r : ℝ) ^ 3 ≤ x * (L : ℝ) := by
    have hn : r ^ 3 ≤ N * L := Nat.pow_nthRoot_le (Or.inl (by decide))
    dsimp [x]
    exact_mod_cast hn
  have hrle : (r : ℝ) ≤ (x * (L : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (by positivity : (0 : ℝ) ≤ r)
      (by positivity : 0 ≤ x * (L : ℝ)) (by norm_num : (0 : ℝ) < 3)).mpr
    rw [show (r : ℝ) ^ (3 : ℝ) = (r : ℝ) ^ (3 : ℕ) by
      exact Real.rpow_natCast (r : ℝ) 3]
    exact hrpow_nat
  have hqreal : (q : ℝ) ≤ (r : ℝ) + 1 := by
    have hq' : q ≤ r + 1 := hq
    exact_mod_cast hq'
  have hqroot : (q : ℝ) ≤ 2 * (x * (L : ℝ)) ^ (1 / 3 : ℝ) := by nlinarith
  have haux1 : (x * (L : ℝ)) ^ (1 / 3 : ℝ) ≤ (x * (4 * y)) ^ (1 / 3 : ℝ) := by
    apply Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    exact mul_le_mul_of_nonneg_left hLbound hx0.le
  have hfour : (4 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
    rw [one_div]
    apply (Real.rpow_inv_le_iff_of_pos (by norm_num : (0 : ℝ) ≤ 4)
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 3)).mpr
    norm_num [Real.rpow_natCast]
  have hRpos : 0 < R := Real.rpow_pos_of_pos hx0 _
  have hTpos : 0 < T := Real.rpow_pos_of_pos hy0 _
  have haux2 : (x * (4 * y)) ^ (1 / 3 : ℝ) ≤ 2 * R * T := by
    rw [Real.mul_rpow hx0.le (by positivity), Real.mul_rpow (by norm_num) hy0.le]
    dsimp only [R, T]
    nlinarith [mul_nonneg (show 0 ≤ x ^ (1 / 3 : ℝ) by positivity)
      (show 0 ≤ y ^ (1 / 3 : ℝ) by positivity),
      mul_nonneg (show 0 ≤ 2 - (4 : ℝ) ^ (1 / 3 : ℝ) by linarith)
        (show 0 ≤ x ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) by positivity)]
  have hqbound : (q : ℝ) ≤ 4 * R * T := by nlinarith
  have hcountreal : (7 : ℝ) * x ≤ 32 * q * f N := by
    dsimp [x]
    exact_mod_cast hcount
  have hbig : (7 : ℝ) * x ≤ 128 * R * T * f N := by
    calc
      (7 : ℝ) * x ≤ 32 * q * f N := hcountreal
      _ ≤ 32 * (4 * R * T) * f N := by gcongr
      _ = 128 * R * T * f N := by ring
  have hxpow : x = R * x ^ (2 / 3 : ℝ) := by
    dsimp only [R]
    rw [← Real.rpow_add hx0, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
  have hcancel : R * (7 * x ^ (2 / 3 : ℝ)) ≤ R * (128 * T * f N) := by
    rw [hxpow] at hbig
    nlinarith
  have hbound : 7 * x ^ (2 / 3 : ℝ) ≤ 128 * T * f N :=
    le_of_mul_le_mul_left hcancel hRpos
  change (7 / 128 : ℝ) * x ^ (2 / 3 : ℝ) / T ≤ f N
  apply (div_le_iff₀ hTpos).mpr
  nlinarith

/-- A precise finite bound, once proved, formally gives the target for `ε > 1/3`. -/
theorem erdos_773_of_exact_quantitative
    (hF : ∀ᶠ N : ℕ in atTop, ∃ q : ℕ,
      q ≤ Nat.nthRoot 3 (N * (1 + Nat.log 2 N)) + 1 ∧
      7 * N ≤ 32 * q * Finset.maxSidonSubsetCard
        (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N))) :
    ∀ ε : ℝ, (1 / 3 : ℝ) < ε → ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard
          (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
  have hp := exact_quantitative_to_power_log
    (fun N => Finset.maxSidonSubsetCard
      (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N))) hF
  exact erdos_773_of_power_log_bound (1 / 3) (7 / 128) (by norm_num) hp

end Erdos773Asymptotics
