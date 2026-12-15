import Submission.HighMinPower
import Submission.PoolDecay
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Budgets for the high minimum degree reduction

All the decimal exponents are exact real rationals. The comparisons below
use strict gaps of exponents; the floor and ceiling bounds are retained when
passing to the natural-number routing budgets.
-/

namespace Erdos184.HighMinScale

open Filter

noncomputable def c (n : ℕ) : ℝ := power n (-0.001)
noncomputable def density (n : ℕ) : ℝ := c n ^ 3 / 80
noncomputable def coreSize (n : ℕ) : ℝ := c n * (n : ℝ) / 2
noncomputable def coreCap (n : ℕ) : ℝ := 2 / c n
noncomputable def coreDegree (n : ℕ) : ℝ := power n 0.998 / 8

lemma c_pos {n : ℕ} (hn : 1 ≤ n) : 0 < c n := power_pos hn _
lemma c_le_one {n : ℕ} (hn : 1 ≤ n) : c n ≤ 1 :=
  (power_mono hn (show (-0.001 : ℝ) ≤ 0 by norm_num)).trans_eq (power_zero _)

lemma c_mul_order {n : ℕ} (hn : 1 ≤ n) : c n * (n : ℝ) = (n : ℝ) ^ (999 / 1000 : ℝ) := by
  rw [c, ← power_one n, ← power_add hn, show (-0.001 : ℝ) + 1 = 999 / 1000 by norm_num]
  rw [power_one]
  rfl

lemma density_pos {n : ℕ} (hn : 1 ≤ n) : 0 < density n := by
  have := c_pos hn
  unfold density
  positivity

lemma density_le_eightieth {n : ℕ} (hn : 1 ≤ n) : density n ≤ 1 / 80 :=
  div_le_div_of_nonneg_right (pow_le_one₀ (c_pos hn).le (c_le_one hn)) (by norm_num)

lemma coreSize_pos {n : ℕ} (hn : 1 ≤ n) : 0 < coreSize n := by
  have := c_pos hn
  have : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold coreSize
  positivity

lemma coreDegree_pos {n : ℕ} (hn : 1 ≤ n) : 0 < coreDegree n :=
  div_pos (power_pos hn _) (by norm_num)

lemma twice_coreDegree {n : ℕ} (hn : 1 ≤ n) : 2 * coreDegree n = c n ^ 2 * (n : ℝ) / 4 := by
  rw [coreDegree, c, power_pow, ← power_one n, ← power_add hn,
    show (-0.001 : ℝ) * (2 : ℕ) + 1 = 0.998 by norm_num]
  ring

private lemma density_eq (n : ℕ) : density n = power n (-0.003) / 80 := by
  rw [density, c, power_pow, show (-0.001 : ℝ) * (3 : ℕ) = -0.003 by norm_num]

noncomputable def heavyThreshold (n : ℕ) : ℕ := ⌈power n (9 / 8)⌉₊
noncomputable def crossMass (n : ℕ) : ℕ := ⌈power n 1.14⌉₊
noncomputable def portDegree (n : ℕ) : ℕ := ⌊power n 0.8⌋₊
noncomputable def batch (n : ℕ) : ℕ := ⌊power n 0.25⌋₊
noncomputable def crossVisits (n : ℕ) : ℕ := ⌊power n 0.9⌋₊
noncomputable def margin (n : ℕ) : ℝ := density n * coreSize n
noncomputable def crossLength (n : ℕ) : ℕ := ⌈8 / density n⌉₊
noncomputable def portCap (n : ℕ) : ℝ := 2 * (crossMass n : ℝ) / (portDegree n : ℝ)

lemma heavyThreshold_pos {n : ℕ} (hn : 1 ≤ n) : 0 < heavyThreshold n :=
  Nat.one_le_ceil_iff.mpr (power_pos hn _)

private lemma floor_power_pos {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    0 < ⌊power n a⌋₊ :=
  Nat.floor_pos.mpr ((power_zero n).symm.trans_le (power_mono hn ha))

lemma portDegree_pos {n : ℕ} (hn : 1 ≤ n) : 0 < portDegree n := floor_power_pos hn (by norm_num)
lemma batch_pos {n : ℕ} (hn : 1 ≤ n) : 0 < batch n := floor_power_pos hn (by norm_num)
lemma crossVisits_pos {n : ℕ} (hn : 1 ≤ n) : 0 < crossVisits n := floor_power_pos hn (by norm_num)

lemma crossLength_ge {n : ℕ} (hn : 1 ≤ n) : 8 ≤ density n * (crossLength n : ℝ) := by
  rw [mul_comm]
  exact (div_le_iff₀ (density_pos hn)).mp (Nat.le_ceil _)

lemma margin_div_eight_le_degree {n : ℕ} (hn : 1 ≤ n) : margin n / 8 ≤ coreDegree n := by
  have hx : 0 ≤ power n 0.998 := power_nonneg n _
  have he : margin n / 8 = power n 0.996 / 1280 := by
    unfold margin coreSize c
    rw [density_eq, ← power_one n, ← power_add hn]
    rw [show (-0.001 : ℝ) + 1 = 0.999 by norm_num]
    calc
      _ = (power n (-0.003) * power n 0.999) / 1280 := by ring
      _ = _ := by rw [← power_add hn, show (-0.003 : ℝ) + 0.999 = 0.996 by norm_num]
  rw [he, coreDegree]
  have h := power_mono hn (show (0.996 : ℝ) ≤ 0.998 by norm_num)
  linarith only [hx, h]

/-- Numerical conditions for crossing-edge routing and its linear cost. -/
structure CrossBudget (n : ℕ) : Prop where
  edge_room : coreCap n ^ 2 * (heavyThreshold n : ℝ) ≤ (crossMass n : ℝ)
  port_room : portCap n < coreSize n
  degree_quarter : 4 * (portDegree n : ℝ) ≤ coreSize n
  degree_loss : (portDegree n : ℝ) + 2 * (crossVisits n : ℝ) ≤ margin n / 8
  static_room : portCap n + 2 * (batch n : ℝ) + (batch n : ℝ) * ((crossLength n : ℝ) + 1) +
    (crossMass n : ℝ) * (crossLength n : ℝ) / (crossVisits n : ℝ) ≤ margin n / 8
  reduced_cost : (portCap n + coreCap n) ^ 2 ≤ (n : ℝ)
  lift_cost : coreCap n * (crossMass n : ℝ) / (batch n : ℝ) ≤ (n : ℝ)

private lemma upperC (a : ℝ) (ha : 0 ≤ a := by positivity) : Upper (fun _ ↦ a) 0 := Upper.const ha
private lemma lowerC (a : ℝ) (ha : 0 < a := by positivity) : Lower (fun _ ↦ a) 0 := Lower.const ha

private lemma lower_coreSize : Lower coreSize 0.999 := by
  change Lower (fun n ↦ power n (-0.001) * (n : ℝ) / 2) 0.999
  simpa only [show ((-0.001 : ℝ) + 1) - 0 = 0.999 by norm_num] using
    ((Lower.of_power (-0.001)).mul Lower.cast_order).div (upperC 2) (by norm_num)

private lemma lower_density : Lower density (-0.003) := by
  rw [show density = (fun n ↦ power n (-0.003) / 80) from funext density_eq]
  simpa only [sub_zero] using
    (Lower.of_power (-0.003)).div (upperC 80) (by norm_num)

private lemma lower_margin_eighth : Lower (fun n ↦ margin n / 8) 0.996 := by
  simpa only [margin, show ((-0.003 : ℝ) + 0.999) - 0 = 0.996 by norm_num] using
    (lower_density.mul lower_coreSize).div (upperC 8) (by norm_num)

private lemma upper_coreCap : Upper coreCap 0.001 := by
  change Upper (fun n ↦ 2 / power n (-0.001)) 0.001
  simpa only [show (0 : ℝ) - (-0.001) = 0.001 by norm_num] using
    (upperC 2).div (Lower.of_power (-0.001))

/-- The crossing budgets follow from `1.127 < 1.14`, the separation from the
core order and margin, and the sublinear exponents for the two costs. -/
theorem eventually_crossBudget : ∀ᶠ n : ℕ in atTop, CrossBudget n := by
  have hE : Upper (fun n ↦ (heavyThreshold n : ℝ)) (9 / 8) :=
    (Upper.of_power (9 / 8)).ceil (by norm_num)
  have hM : Upper (fun n ↦ (crossMass n : ℝ)) 1.14 := (Upper.of_power 1.14).ceil (by norm_num)
  have hD : Upper (fun n ↦ (portDegree n : ℝ)) 0.8 := (Upper.of_power 0.8).floor
  have hb : Upper (fun n ↦ (batch n : ℝ)) 0.25 := (Upper.of_power 0.25).floor
  have hT : Upper (fun n ↦ (crossVisits n : ℝ)) 0.9 := (Upper.of_power 0.9).floor
  have hL : Upper (fun n ↦ (crossLength n : ℝ)) 0.003 := by
    simpa only [crossLength, show (0 : ℝ) - (-0.003) = 0.003 by norm_num] using
      ((upperC 8).div lower_density).ceil (by norm_num)
  have hPort : Upper portCap 0.34 := by
    change Upper (fun n ↦ 2 * (crossMass n : ℝ) / (portDegree n : ℝ)) 0.34
    simpa only [portDegree, show ((0 : ℝ) + 1.14) - 0.8 = 0.34 by norm_num] using
      ((upperC 2).mul hM).div ((Lower.of_power 0.8).floor (by norm_num))
  have e₁ := ((upper_coreCap.pow 2).mul hE).lt_lower
    ((Lower.of_power 1.14).ceil) (by norm_num)
  have e₂ := hPort.lt_lower lower_coreSize (by norm_num)
  have e₃ := ((upperC 4).mul hD).lt_lower lower_coreSize (by norm_num)
  have e₄ := (hD.add ((upperC 2).mul hT)).lt_lower lower_margin_eighth (by norm_num)
  have e₅ := (((hPort.add ((upperC 2).mul hb)).add (hb.mul (hL.add (upperC 1)))).add
    ((hM.mul hL).div ((Lower.of_power 0.9).floor (by norm_num)))).lt_lower
      lower_margin_eighth (by norm_num)
  have e₆ := ((hPort.add upper_coreCap).pow 2).lt_lower Lower.cast_order (by norm_num)
  have e₇ := ((upper_coreCap.mul hM).div ((Lower.of_power 0.25).floor (by norm_num))).lt_lower
    Lower.cast_order (by norm_num)
  filter_upwards [e₁, e₂, e₃, e₄, e₅, e₆, e₇] with n h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁.le, h₂, h₃.le, h₄.le, h₅.le, h₆.le, h₇.le⟩

noncomputable def poolRate (n : ℕ) : ℝ := power n (-0.02)
noncomputable def rankList (n : ℕ) : ℕ := ⌊power n 0.994⌋₊
noncomputable def rankDepth (n : ℕ) : ℕ := ⌈power n 0.005⌉₊
noncomputable def hits (n : ℕ) : ℕ := ⌊power n 0.96⌋₊
noncomputable def topRate (n : ℕ) : ℝ := power n (-0.008)
noncomputable def topList (n : ℕ) : ℕ := ⌊power n 0.993⌋₊
noncomputable def topSteps (n : ℕ) : ℕ := ⌈power n 0.01⌉₊
noncomputable def spokeCap (n : ℕ) : ℕ := ⌈power n 0.1⌉₊
noncomputable def bridgeCap (n : ℕ) : ℕ := ⌊power n 1.08⌋₊
noncomputable def bulkVisits (n : ℕ) : ℕ := ⌊power n 0.94⌋₊
noncomputable def bulkLengthCap (n : ℕ) : ℝ := ((rankDepth n : ℝ) + 3) * coreCap n
noncomputable def poolMass (n : ℕ) : ℝ := 3 * poolRate n * (n : ℝ) + 2 * (hits n : ℝ) * (topSteps n : ℝ)

lemma poolRate_pos {n : ℕ} (hn : 1 ≤ n) : 0 < poolRate n := power_pos hn _
lemma topRate_nonneg (n : ℕ) : 0 ≤ topRate n := power_nonneg n _
lemma topRate_le_one {n : ℕ} (hn : 1 ≤ n) : topRate n ≤ 1 :=
  (power_mono hn (show (-0.008 : ℝ) ≤ 0 by norm_num)).trans_eq (power_zero _)
lemma topList_pos {n : ℕ} (hn : 1 ≤ n) : 0 < topList n := floor_power_pos hn (by norm_num)
lemma spokeCap_pos {n : ℕ} (hn : 1 ≤ n) : 0 < spokeCap n := Nat.one_le_ceil_iff.mpr (power_pos hn _)
lemma bulkVisits_pos {n : ℕ} (hn : 1 ≤ n) : 0 < bulkVisits n := floor_power_pos hn (by norm_num)

/-- Numerical conditions for deterministic preparation and closure of the pools. -/
structure PoolBudget (n : ℕ) : Prop where
  rate : poolRate n ≤ 1 / 2
  seed_room : 8 * (1 / coreSize n + 2 * coreCap n * ((n : ℝ) /
    ((poolRate n / 2) * (heavyThreshold n : ℝ)))) ≤ poolRate n
  rank_room : (rankList n : ℝ) ≤ density n / 4 * coreDegree n
  rank_decay : (1 - density n / 4) ^ rankDepth n * (n : ℝ) < 1
  top_density : topRate n * (n : ℝ) ≤ (topList n : ℝ)
  top_decay : (1 - topRate n) ^ topSteps n * ((n : ℝ) + (n : ℝ)^2) < 1
  top_room : poolMass n + (topList n : ℝ) ≤ (rankList n : ℝ)
  pool_size : poolMass n ≤ 4 * power n 0.98
  bridges : (bridgeCap n : ℝ) ≤ (poolRate n / 2)^2 * (heavyThreshold n : ℝ)
  spokes : 2 * n / spokeCap n + spokeCap n + 2 ≤ hits n
  local_room : (n : ℝ) * bulkLengthCap n / (bulkVisits n : ℝ) + (rankDepth n : ℝ) + 2 +
    2 * ((spokeCap n : ℝ) + 2 * (bulkVisits n : ℝ)) < (hits n : ℝ)
  bridge_room : (n : ℝ) * bulkLengthCap n + (n : ℝ) *
    ((n : ℝ) * bulkLengthCap n / (bulkVisits n : ℝ) + 2) < (bridgeCap n : ℝ)

private lemma lower_poolRate_half : Lower (fun n ↦ poolRate n / 2) (-0.02) := by
  simpa only [poolRate, sub_zero] using (Lower.of_power (-0.02)).div (upperC 2) (by norm_num)

private lemma lower_density_quarter : Lower (fun n ↦ density n / 4) (-0.003) := by
  simpa only [sub_zero] using lower_density.div (upperC 4) (by norm_num)

/-- The rank and top-up decay are obtained from logarithmic comparisons. The
bridge budget has exponent `1.08`, between `1.066` and `1.085`. -/
theorem eventually_poolBudget : ∀ᶠ n : ℕ in atTop, PoolBudget n := by
  have hE : Lower (fun n ↦ (heavyThreshold n : ℝ)) (9 / 8) := (Lower.of_power (9 / 8)).ceil
  have hp : Upper poolRate (-0.02) := Upper.of_power _
  have hm : Upper (fun n ↦ (rankList n : ℝ)) 0.994 := (Upper.of_power 0.994).floor
  have hmₗ : Lower (fun n ↦ (rankList n : ℝ)) 0.994 := (Lower.of_power 0.994).floor (by norm_num)
  have hR : Upper (fun n ↦ (rankDepth n : ℝ)) 0.005 := (Upper.of_power 0.005).ceil (by norm_num)
  have hr : Upper (fun n ↦ (hits n : ℝ)) 0.96 := (Upper.of_power 0.96).floor
  have hrₗ : Lower (fun n ↦ (hits n : ℝ)) 0.96 := (Lower.of_power 0.96).floor (by norm_num)
  have hq : Upper topRate (-0.008) := Upper.of_power _
  have hm' : Upper (fun n ↦ (topList n : ℝ)) 0.993 := (Upper.of_power 0.993).floor
  have ht : Upper (fun n ↦ (topSteps n : ℝ)) 0.01 := (Upper.of_power 0.01).ceil (by norm_num)
  have hA : Upper (fun n ↦ (spokeCap n : ℝ)) 0.1 := (Upper.of_power 0.1).ceil (by norm_num)
  have hT : Upper (fun n ↦ (bulkVisits n : ℝ)) 0.94 := (Upper.of_power 0.94).floor
  have hB : Upper (fun n ↦ (bridgeCap n : ℝ)) 1.08 := (Upper.of_power 1.08).floor
  have hseed := ((upperC 3).mul hp).mul Upper.cast_order
  have htop := ((upperC 2).mul hr).mul ht
  have hwork := Upper.cast_order.mul ((hR.add (upperC 3)).mul upper_coreCap)
  have hsat := hwork.div ((Lower.of_power 0.94).floor (by norm_num))
  have e₁ := hp.lt_lower (lowerC (1 / 2)) (by norm_num)
  have e₂ := ((upperC 8).mul (((upperC 1).div lower_coreSize).add
    (((upperC 2).mul upper_coreCap).mul (Upper.cast_order.div (lower_poolRate_half.mul hE))))).lt_lower
      (Lower.of_power (-0.02)) (by norm_num)
  have hcoreDeg : Lower coreDegree (0.998 - 0) :=
    (Lower.of_power 0.998).div (upperC 8) (by norm_num)
  have e₃ := hm.lt_lower (lower_density_quarter.mul hcoreDeg) (by norm_num)
  have e₄ := Upper.cast_order.log_lt_lower (lower_density_quarter.mul ((Lower.of_power 0.005).ceil))
    (ε := 0.0005) (by norm_num) (by norm_num)
  have e₅ := (hq.mul Upper.cast_order).lt_lower ((Lower.of_power 0.993).floor (by norm_num)) (by norm_num)
  have e₆ := (Upper.cast_order.add (Upper.cast_order.pow 2)).log_lt_lower
    ((Lower.of_power (-0.008)).mul ((Lower.of_power 0.01).ceil))
    (ε := 0.0005) (by norm_num) (by norm_num)
  have e₇ := ((hseed.add htop).add hm').lt_lower hmₗ (by norm_num)
  have e₈ := htop.lt_lower (Lower.of_power 0.98) (by norm_num)
  have hbridge := lower_poolRate_half.mul lower_poolRate_half
  have e₉ := hB.lt_lower (hbridge.mul hE) (by norm_num)
  have e₁₀ := (((((upperC 2).mul Upper.cast_order).div ((Lower.of_power 0.1).ceil)).add hA).add
    (upperC 2)).lt_lower hrₗ (by norm_num)
  have e₁₁ := (((hsat.add hR).add (upperC 2)).add ((upperC 2).mul (hA.add ((upperC 2).mul hT)))).lt_lower
    hrₗ (by norm_num)
  have e₁₂ := (hwork.add (Upper.cast_order.mul (hsat.add (upperC 2)))).lt_lower
    ((Lower.of_power 1.08).floor (by norm_num)) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂]
    with n hn h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨h₁.le, h₂.le, h₃.le, ?_, h₅.le, ?_, h₇.le, ?_, ?_, ?_, h₁₁, h₁₂⟩
  · apply Pool.geometric_decay_of_log_lt _ hn₀ h₄
    linarith only [density_le_eightieth hn]
  · exact Pool.geometric_decay_of_log_lt (topRate_le_one hn) (by positivity) h₆
  · have he : 3 * poolRate n * (n : ℝ) = 3 * power n 0.98 := by
      rw [mul_assoc, poolRate, ← power_one n, ← power_add hn,
        show (-0.02 : ℝ) + 1 = 0.98 by norm_num]
    change 3 * poolRate n * (n : ℝ) + 2 * (hits n : ℝ) * (topSteps n : ℝ) ≤ _
    rw [he]
    linarith only [h₈]
  · simpa only [pow_two, poolRate] using h₉.le
  · have ha : ((2 * n / spokeCap n + spokeCap n + 2 : ℕ) : ℝ) ≤
        2 * (n : ℝ) / (spokeCap n : ℝ) + (spokeCap n : ℝ) + 2 := by
      push_cast
      gcongr
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        (Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := spokeCap n))
    exact_mod_cast (ha.trans h₁₀.le)

/-- Rounding the quotient of work by visits down is safe for the local and
bridge room bounds that will be passed to `PoolClose.Budget.of_div`. -/
lemma PoolBudget.bulk_room {n k : ℕ} (h : PoolBudget n) (hk : (k : ℝ) ≤ coreCap n) :
    n * ((rankDepth n + 3) * k) / bulkVisits n + rankDepth n + 2 +
        2 * (spokeCap n + 2 * bulkVisits n) < hits n ∧
    n * ((rankDepth n + 3) * k) + n * (n * ((rankDepth n + 3) * k) / bulkVisits n + 2) < bridgeCap n := by
  have hl : ((n * ((rankDepth n + 3) * k) : ℕ) : ℝ) ≤ (n : ℝ) * bulkLengthCap n := by
    unfold bulkLengthCap
    push_cast
    gcongr
  have hd : ((n * ((rankDepth n + 3) * k) / bulkVisits n : ℕ) : ℝ) ≤
      (n : ℝ) * bulkLengthCap n / (bulkVisits n : ℝ) :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right hl (Nat.cast_nonneg _))
  constructor
  · have hu := add_le_add_left (add_le_add_left (add_le_add_left hd (rankDepth n : ℝ)) 2)
      (2 * ((spokeCap n : ℝ) + 2 * (bulkVisits n : ℝ)))
    exact_mod_cast hu.trans_lt h.local_room
  · have hu := add_le_add hl (mul_le_mul_of_nonneg_left (add_le_add_left hd 2) (Nat.cast_nonneg n))
    exact_mod_cast hu.trans_lt h.bridge_room

/-- The pool union has sufficient power saving even after raising its order
to the exponent of `SmallPowerBound`. -/
lemma pool_power_le {n : ℕ} (hn : 1 ≤ n) {w : ℕ} (hw : (w : ℝ) ≤ 4 * power n 0.98) :
    (w : ℝ) ^ (101 / 100 : ℝ) ≤ (4 : ℝ) ^ (101 / 100 : ℝ) * (n : ℝ) := by
  calc
    _ ≤ (4 * power n 0.98) ^ (101 / 100 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hw (by norm_num)
    _ = (4 : ℝ) ^ (101 / 100 : ℝ) * power n (0.98 * (101 / 100 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (power_nonneg _ _), power_rpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((power_mono hn (show (0.98 : ℝ) * (101 / 100) ≤ 1 by norm_num)).trans_eq (power_one n))
      (by positivity)

end Erdos184.HighMinScale
