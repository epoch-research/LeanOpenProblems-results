import Submission.Statements
import Submission.Recurrence

/-! # Uniform estimates for retiring a stable pair of cores

The relative threshold `c` varies with the graph. Its upper bound pays for the
routing losses; its degree floor pays for the absolute routing threshold, for
rounding the packet capacity, and for the number of new quotient vertices.
-/

namespace EG.GeneralAux
open Filter

/-- The large-order conditions beyond those supplied by the core and split lemmas. -/
structure LargeOrder (n : ℕ) : Prop where
  pos : (0 : ℝ) < n
  log_ge : 10 ≤ Real.log n
  degree_ge : 32000 ≤ (n : ℝ) ^ (0.999 : ℝ)
  portal_scale : 2 * (Real.log n) ^ 2 ≤ (n : ℝ) ^ (0.999 : ℝ)

theorem eventually_largeOrder : ∀ᶠ n : ℕ in atTop, LargeOrder n := by
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 0.999)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (Real.tendsto_log_atTop.eventually_ge_atTop 10).natCast_atTop,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.999)).eventually_ge_atTop 32000).natCast_atTop,
    hlog.natCast_atTop] with n hn hx hd hl
  refine ⟨Nat.cast_pos.mpr hn, hx, hd, ?_⟩
  change ‖Real.log n ^ (2 : ℝ)‖ ≤ 1 / 2 * ‖(n : ℝ) ^ (0.999 : ℝ)‖ at hl
  rw [Real.rpow_ofNat, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hl
  linarith only [hl]

theorem LargeOrder.tiny {n : ℕ} (h : LargeOrder n) {c : ℝ} (hle : c ≤ 1 / (Real.log n) ^ 12) :
    c ≤ 1 / 1000000000000 := calc
  c ≤ 1 / (Real.log n) ^ 12 := hle
  _ ≤ 1 / (10 : ℝ) ^ 12 := div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (pow_le_pow_left₀ (by norm_num) h.log_ge 12)
  _ = _ := by norm_num

theorem LargeOrder.log_error {n : ℕ} (h : LargeOrder n) {j : ℕ} (hj : 2 ≤ j) :
    (n : ℝ) / (Real.log n) ^ j ≤ Recurrence.logError n :=
  div_le_div_of_nonneg_left h.pos.le (pow_pos (by linarith only [h.log_ge]) 2)
    (pow_le_pow_right₀ (by linarith only [h.log_ge]) hj)

theorem LargeOrder.two_errors_le {n : ℕ} (h : LargeOrder n) :
    2 * Recurrence.logError n ≤ n := by
  have hx : (2 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith only [h.log_ge, sq_nonneg (Real.log n - 1)]
  rw [Recurrence.logError, ← mul_div_assoc]
  apply (div_le_iff₀ (by linarith only [hx])).mpr
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hx h.pos.le

/-- `Nc ≥ Nc^100 ≥ N^.999` pays for one portal per part, at most `2/c`. -/
theorem LargeOrder.portals {n : ℕ} (h : LargeOrder n) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hfloor : (n : ℝ) ^ (0.999 : ℝ) ≤ n * c ^ 100) :
    2 / c ≤ Recurrence.logError n := by
  apply (div_le_iff₀ hc).mpr
  rw [Recurrence.logError, div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos (by linarith only [h.log_ge]) 2)).mpr
  exact h.portal_scale.trans (hfloor.trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hc.le hc1 (by decide)) h.pos.le))

/-- One spare power of a sufficiently small `c` absorbs any of the fixed routing constants. -/
private theorem absorb {c M : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hm : 0 ≤ M) (hMc : M * c ≤ 1)
    {i j : ℕ} (hij : i < j) : M * c ^ j ≤ c ^ i := calc
  _ ≤ M * c ^ (i + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc hc1 hij) hm
  _ = (M * c) * c ^ i := by rw [pow_succ]; ring
  _ ≤ _ := mul_le_of_le_one_left (pow_nonneg hc _) hMc

/-- The same integer caps work in every part of the tight core. The estimates use
`a = c/8`, the lower bound `a*s ≥ N*c²/16`, and `routingLength a * c ≤ 161`. -/
theorem retirement_budget {N c : ℝ} {A H : Vert} (hN : 0 ≤ N) (hc : 0 < c)
    (htiny : c ≤ 1 / 1000000000000) (hfloor : 32000 ≤ N * c ^ 100)
    (hsize : N * c / 2 ≤ A.card) (hsize' : (A.card : ℝ) ≤ N) (hH : (H.card : ℝ) ≤ N * c ^ 70) :
    ClusterBudget A H (c / 8) ⌊N * c ^ 30⌋₊ ⌊N * c ^ 10⌋₊ := by
  let a := c / 8
  let D := ⌊N * c ^ 30⌋₊
  let B := ⌊N * c ^ 10⌋₊
  change ClusterBudget A H a D B
  have hc1 : c ≤ 1 := by linarith only [htiny]
  have ha : 0 < a := div_pos hc (by norm_num)
  have scale {i j : ℕ} (hij : i ≤ j) : N * c ^ j ≤ N * c ^ i :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc.le hc1 hij) hN
  have hD : (D : ℝ) ≤ N * c ^ 30 := Nat.floor_le (mul_nonneg hN (pow_nonneg hc.le _))
  have hB : (B : ℝ) ≤ N * c ^ 10 := Nat.floor_le (mul_nonneg hN (pow_nonneg hc.le _))
  have hP : N * c ^ 2 / 16 ≤ a * A.card := by
    dsimp only [a]; linarith only [mul_le_mul_of_nonneg_left hsize hc.le]
  have len : (routingLength a : ℝ) * c ≤ 161 := by
    have he : 20 / a = 160 / c := by dsimp only [a]; ring
    have hl : (routingLength a : ℝ) ≤ 160 / c + 1 := by
      rw [routingLength, he]; exact (Nat.ceil_lt_add_one (by positivity)).le
    calc
      _ ≤ (160 / c + 1) * c := mul_le_mul_of_nonneg_right hl hc.le
      _ = 160 + c := by rw [add_mul, div_mul_cancel₀ _ hc.ne', one_mul]
      _ ≤ _ := by linarith only [hc1]
  have routes (i : ℕ) : (N * c ^ (i+1)) * (routingLength a : ℝ) ≤ 161 * (N * c ^ i) := calc
    _ = (N * c ^ i) * ((routingLength a : ℝ) * c) := by rw [pow_succ]; ring
    _ ≤ (N * c ^ i) * 161 := mul_le_mul_of_nonneg_left len (mul_nonneg hN (pow_nonneg hc.le _))
    _ = _ := mul_comm ..
  refine ⟨ha, ?_, Nat.floor_pos.mpr ?_, Nat.floor_mono (scale (by decide)), ?_, ?_, ?_⟩
  · linarith only [hfloor, scale (by decide : 2 ≤ 100), hP]
  · linarith only [hfloor, scale (by decide : 10 ≤ 100)]
  · have h : 2 * c ^ 30 ≤ c := by
      simpa only [pow_one] using absorb hc.le hc1 (by norm_num : (0 : ℝ) ≤ 2)
        (by linarith only [htiny]) (by decide : 1 < 30)
    exact Nat.cast_le.mp (show (D : ℝ) ≤ A.card by
      linarith only [hD, mul_le_mul_of_nonneg_left h hN, hsize])
  · have bl := (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (routingLength a))).trans (routes 9)
    -- The four forbidden/endpoint charges sum to at most `165*N*c^9`.
    have pay := mul_le_mul_of_nonneg_left (absorb hc.le hc1 (by norm_num : (0 : ℝ) ≤ 42240)
      (by linarith only [htiny]) (by decide : 2 < 9)) hN
    linarith only [hD.trans (scale (by decide : 9 ≤ 30)), hH.trans (scale (by decide : 9 ≤ 70)),
      hB.trans (scale (by decide : 9 ≤ 10)), bl, pay, hP]
  · have dl := (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (routingLength a))).trans (routes 29)
    have work : ((A.card : ℝ) * D) * routingLength a ≤ 161 * (N ^ 2 * c ^ 29) := calc
      _ = (A.card : ℝ) * ((D : ℝ) * routingLength a) := mul_assoc ..
      _ ≤ N * (161 * (N * c ^ 29)) := mul_le_mul hsize' dl (by positivity) hN
      _ = _ := by ring
    have available : N ^ 2 * c ^ 4 / 256 ≤ (a * A.card) ^ 2 := calc
      _ = (N * c ^ 2 / 16) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hP 2
    have pay := mul_le_mul_of_nonneg_left (absorb hc.le hc1 (by norm_num : (0 : ℝ) ≤ 4121600000)
      (by linarith only [htiny]) (by decide : 4 < 29)) (sq_nonneg N)
    linarith only [work, available, pay]

end EG.GeneralAux
