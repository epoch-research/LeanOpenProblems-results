import FormalConjecturesUtil
import Submission.LCBase

/-! # Dyadic mantissa buckets and their exact grid representation -/

namespace LogCut

/-- Dyadic mantissa bucket for a nonnegative radius; at zero we use bucket zero. -/
noncomputable def mantbin (m : ℕ) (r : ℝ) : ℤ :=
  if r = 0 then 0 else ⌊(m : ℝ) * (r / (2 : ℝ) ^ (Int.log 2 r) - 1)⌋

noncomputable def radbin (m : ℕ) (x : ℝ) : ℤ := mantbin m (normT x)

@[simp] theorem mantbin_zero (m : ℕ) : mantbin m 0 = 0 := by simp [mantbin]

theorem dyadic_bounds {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ Int.log 2 r ≤ r ∧ r < (2 : ℝ) ^ Int.log 2 r * 2 := by
  constructor
  · exact_mod_cast Int.zpow_log_le_self (b := 2) (by decide) hr
  · have h := Int.lt_zpow_succ_log_self (b := 2) (by decide) r
    simpa [zpow_add₀] using h

theorem dyadic_log_eq {r : ℝ} {e : ℤ} (hlo : (2 : ℝ)^e ≤ r)
    (hhi : r < (2 : ℝ)^e * 2) : Int.log 2 r = e := by
  have hp : 0 < r := lt_of_lt_of_le (zpow_pos (by norm_num) e) hlo
  have hl := (Int.zpow_le_iff_le_log (b := 2) (by decide) hp).mp (by exact_mod_cast hlo)
  have hh := (Int.lt_zpow_iff_log_lt (b := 2) (x := e + 1) (by decide) hp).mp
    (by simpa [zpow_add₀] using hhi)
  omega

theorem mantbin_bounds {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ mantbin m r ∧ mantbin m r < (m : ℤ) := by
  rcases hr.eq_or_lt with h | h
  · simp [← h, hm]
  have hs : 0 < (2 : ℝ) ^ Int.log 2 r := by positivity
  have ⟨hl, hh⟩ := dyadic_bounds h
  have h1 : 1 ≤ r / (2 : ℝ)^Int.log 2 r := (one_le_div hs).mpr hl
  have h2 : r / (2 : ℝ)^Int.log 2 r < 2 := (div_lt_iff₀ hs).mpr (by linarith)
  simp only [mantbin, if_neg h.ne', Int.floor_nonneg, Int.floor_lt, Int.cast_natCast]
  exact ⟨mul_nonneg (by positivity) (by linarith), by nlinarith [mul_pos (Nat.cast_pos (α := ℝ).mpr hm) (sub_pos.mpr h2)]⟩

theorem mantbin_zpow_mul (m : ℕ) (e : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    mantbin m ((2 : ℝ)^e * r) = mantbin m r := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  have hs : 0 < (2 : ℝ)^e := by positivity
  have ⟨ha,hb⟩ := dyadic_bounds h
  have hlog : Int.log 2 ((2 : ℝ)^e * r) = e + Int.log 2 r := by
    apply dyadic_log_eq <;> rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    · exact mul_le_mul_of_nonneg_left ha hs.le
    · simpa [mul_assoc] using mul_lt_mul_of_pos_left hb hs
  simp [mantbin, h.ne', (mul_pos hs h).ne', hlog, zpow_add₀, mul_div_mul_left _ _ hs.ne']

/-- Positive-radius endpoint criterion, including the correct half-open convention. -/
theorem mantbin_eq_iff {m : ℕ} {r : ℝ} (hr : 0 < r) (k : ℤ) :
    mantbin m r = k ↔
      (k : ℝ) ≤ (m : ℝ) * (r / (2 : ℝ)^(Int.log 2 r) - 1) ∧
      (m : ℝ) * (r / (2 : ℝ)^(Int.log 2 r) - 1) < (k : ℝ) + 1 := by
  simp [mantbin, hr.ne', Int.floor_eq_iff]

/-- For radii at least one, the fine grid `floor (m*r)` determines the dyadic bucket. -/
theorem mantbin_quantize {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 1 ≤ r) :
    mantbin m (↑⌊(m : ℝ) * r⌋ / (m : ℝ)) = mantbin m r := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < r := by linarith
  let e := Int.log 2 r
  have he : 0 ≤ e := (Int.zpow_le_iff_le_log (b := 2) (x := 0) (by decide) hpos).mp (by simpa)
  let P : ℤ := (2 : ℤ)^e.toNat
  have hP : (P : ℝ) = (2 : ℝ)^e := by
    dsimp [P]; push_cast; rw [← zpow_natCast, Int.toNat_of_nonneg he]
  have hp : 0 < (P : ℝ) := by rw [hP]; positivity
  have ⟨ha,hb⟩ := dyadic_bounds hpos
  change (2 : ℝ)^e ≤ r at ha
  change r < (2 : ℝ)^e * 2 at hb
  rw [← hP] at ha hb
  let w := ⌊(m : ℝ) * r⌋
  have hw : (w : ℝ) ≤ m * r := Int.floor_le _
  have hmw : (m : ℤ) * P ≤ w := Int.le_floor.mpr (by push_cast; gcongr)
  have hl : (P : ℝ) ≤ w / (m : ℝ) := (le_div_iff₀ hm').mpr (by exact_mod_cast (mul_comm (m : ℤ) P ▸ hmw))
  have hu : w / (m : ℝ) < (P : ℝ) * 2 := (div_lt_iff₀ hm').mpr (by nlinarith [mul_lt_mul_of_pos_left hb hm'])
  have hlog : Int.log 2 (w / (m : ℝ)) = e := dyadic_log_eq (hP ▸ hl) (hP ▸ hu)
  have hwpos : 0 < (w : ℝ) / (m : ℝ) := hp.trans_le hl
  let k := mantbin m r
  have ⟨hk1,hk2⟩ := (mantbin_eq_iff hpos k).mp rfl
  change _ ≤ _ * (r / (2 : ℝ)^e - 1) at hk1
  change _ * (r / (2 : ℝ)^e - 1) < _ at hk2
  rw [← hP] at hk1 hk2
  have hv1 : (((k + m) * P : ℤ) : ℝ) ≤ m*r := by push_cast; apply (le_div_iff₀ hp).mp; rw [mul_div_assoc]; linarith
  have hv2 : ((k + m) * P : ℤ) ≤ w := Int.le_floor.mpr hv1
  have hv3 : ((k : ℝ) + m) * P ≤ w := by exact_mod_cast hv2
  change mantbin m (w / (m : ℝ)) = k
  rw [mantbin_eq_iff hwpos, hlog, ← hP]
  constructor
  · field_simp [hm'.ne', hp.ne']; nlinarith
  · have hh : (w : ℝ) / m ≤ r := (div_le_iff₀ hm').mpr (by linarith)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_right (div_le_div_of_nonneg_right hh hp.le) 1) hm'.le) hk2

end LogCut
