import Submission.Proof.CriticalTransfer

/-! # Inverting a square-root over log cover budget

This step knows nothing about sieve levels. Use the cover estimate at the
integer square with side `⌈A*k*log(2*k)⌉`. For large `k` this side is at
most `k³`, so the log of the length costs at most `6*log(2*k)`.
-/
namespace Erdos970.Research.Brun.Edge.Buffer.Tail
open Filter Real
noncomputable section

/-- Invert a uniform budget estimate valid on all sufficiently large
lengths. The conclusion includes every positive `k`, not just large `k`. -/
theorem jacobsthal_of_cover_budget {c : ℝ} (hc : 0 < c)
    (budget : ∀ᶠ m : ℕ in atTop, ∀ {k n : ℕ}, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, Sharp.Covered n a m → c * sqrt m / log m ≤ (k : ℝ)) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (uniformLength k : ℝ) ≤
      C * (k : ℝ) ^ 2 * (log (2 * (k : ℝ))) ^ 2 := by
  let A := 6 / c + 2
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [div_pos (by norm_num : (0 : ℝ) < 6) hc]
  have hcA : 6 < c * A := by dsimp only [A]; field_simp; linarith only [hc]
  obtain ⟨N, hN⟩ := eventually_atTop.mp budget
  have hlarge : ∀ᶠ k : ℕ in atTop, (uniformLength k : ℝ) ≤
      (A + 1) ^ 2 * (k : ℝ) ^ 2 * (log (2 * (k : ℝ))) ^ 2 := by
    have hlogk : Tendsto (fun k : ℕ => log (k : ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 : ℕ), hlogk.eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * (A + 1))] with k hkN hk hlog hkA
    let l := log (2 * (k : ℝ))
    let q := (k : ℝ) * l
    let x := ⌈A * q⌉₊
    have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hk₀ := zero_lt_one.trans_le hk'
    have hkl : log k ≤ l := log_le_log hk₀ (by linarith only [hk₀])
    have hl : 1 ≤ l := hlog.trans hkl
    have hqk : (k : ℝ) ≤ q := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hl hk₀.le
    have hq : 1 ≤ q := hk'.trans hqk
    have hlo : A * q ≤ (x : ℝ) := Nat.le_ceil _
    have hhi : (x : ℝ) ≤ (A + 1) * q := by
      have e := Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans hq))
      change (x : ℝ) < A * q + 1 at e
      linarith only [e, hq]
    have hkx : k ≤ x := Nat.cast_le.mp (hqk.trans
      ((le_mul_of_one_le_left (zero_le_one.trans hq) hA).trans hlo))
    have hx₀ : 0 < (x : ℝ) := hk₀.trans_le (Nat.cast_le.mpr hkx)
    have hcube : (x : ℝ) ≤ (k : ℝ) ^ 3 := calc
      _ ≤ (A + 1) * q := hhi
      _ ≤ (A + 1) * ((k : ℝ) * (2 * k)) := by
        have hl' := log_le_sub_one_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hk₀)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by dsimp [l]; linarith only [hl']) hk₀.le)
          (by linarith only [hA])
      _ = (2 * (A + 1)) * (k : ℝ) ^ 2 := by ring
      _ ≤ _ := by simpa only [pow_succ' (k : ℝ) 2] using mul_le_mul_of_nonneg_right hkA (sq_nonneg (k : ℝ))
    have hlen : N ≤ x ^ 2 := hkN.trans (hkx.trans (Nat.le_self_pow (by decide : 2 ≠ 0) x))
    have htop : log (↑(x ^ 2) : ℝ) ≤ 6 * l := by
      have e := log_le_log hx₀ hcube
      rw [log_pow] at e
      rw [Nat.cast_pow, log_pow]; norm_num only [Nat.cast_ofNat] at e ⊢
      linarith only [e, hkl]
    have hb : IntervalBound k (x ^ 2) := by
      intro n hn hnk a
      by_contra! hcov
      have h := hN (x ^ 2) hlen hn hnk a hcov
      have hx₂ : 1 < x ^ 2 := by nlinarith only [hkx, hk]
      have hL := log_pos (Nat.one_lt_cast.mpr hx₂ : 1 < (↑(x ^ 2) : ℝ))
      have e := (div_le_iff₀ hL).mp h
      rw [Nat.cast_pow, sqrt_sq hx₀.le] at e
      rw [Nat.cast_pow] at htop
      have hh : c * (A * q) ≤ (k : ℝ) * (6 * l) := (mul_le_mul_of_nonneg_left hlo hc.le).trans
        (e.trans (mul_le_mul_of_nonneg_left htop hk₀.le))
      have hstrict := mul_lt_mul_of_pos_right hcA (zero_lt_one.trans_le hq)
      dsimp only [q] at hh hstrict
      linarith only [hh, hstrict]
    calc
      _ ≤ (↑(x ^ 2) : ℝ) := Nat.cast_le.mpr (function_le_of_bound hb)
      _ ≤ ((A + 1) * q) ^ 2 := by rw [Nat.cast_pow]; exact pow_le_pow_left₀ hx₀.le hhi 2
      _ = _ := by dsimp only [q,l]; ring
  obtain ⟨K, hK⟩ := eventually_atTop.mp hlarge
  let B := (uniformLength K : ℝ) / (log 2) ^ 2
  let C := max ((A + 1) ^ 2) B
  have hC : 0 < C := (sq_pos_of_pos (by linarith only [hA] : 0 < A + 1)).trans_le (le_max_left ..)
  refine ⟨C, hC, fun k hk => ?_⟩
  by_cases h : K ≤ k
  · exact (hK k h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)) (sq_nonneg _))
  · have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have h2 : 0 < log 2 := log_pos (by norm_num)
    have hl : log 2 ≤ log (2 * (k : ℝ)) := log_le_log (by norm_num) (by linarith only [hk'])
    have hweight : (log 2) ^ 2 ≤ (k : ℝ) ^ 2 * (log (2 * (k : ℝ))) ^ 2 :=
      (pow_le_pow_left₀ h2.le hl 2).trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hk'))
    calc
      _ ≤ (uniformLength K : ℝ) := Nat.cast_le.mpr (function_mono (le_of_not_ge h))
      _ = B * (log 2) ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero _ h2.ne')).symm
      _ ≤ C * ((k : ℝ) ^ 2 * (log (2 * (k : ℝ))) ^ 2) := mul_le_mul (le_max_right ..) hweight
        (sq_nonneg _) hC.le
      _ = _ := by ring

end
end Erdos970.Research.Brun.Edge.Buffer.Tail
