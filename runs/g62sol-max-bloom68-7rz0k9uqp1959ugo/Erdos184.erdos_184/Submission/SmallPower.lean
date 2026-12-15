import Submission.Greedy
import Submission.ReductionInterface

/-! The elementary dyadic cycle bound is more than enough on the small reservoirs. -/

namespace Erdos184

open SimpleGraph CoreThreshold
universe u

private theorem pack_dyadic (j : ℕ) {V : Type u} [Fintype V]
    (G : SimpleGraph V) (s : Finset V) (hG : On G s)
    (he : (edgeCount G : ℝ) ≤ 2 * (2 : ℝ) ^ j * (s.card : ℝ)) :
    Packed G (2 * ((j : ℝ) + 1) * (s.card : ℝ)) := by
  induction j generalizing G with
  | zero => exact (Packed.singletons G).mono (by simpa using he)
  | succ j ih =>
    let d : ℕ := 2 ^ (j + 1)
    have hd : 2 ≤ d := by
      dsimp [d]
      rw [pow_succ]
      have : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
      omega
    have hc : (d : ℝ) = 2 * (2 : ℝ) ^ j := by simp [d, pow_succ, mul_comm]
    have hc' : (d : ℝ) = (2 : ℝ) ^ (j + 1) := by simp [d]
    obtain ⟨H, hh, hpack, hdense⟩ := exists_low_or_short G s hG (L := d)
      (by omega) ((d : ℝ) * s.card)
    have hsparse : (edgeCount H : ℝ) ≤ (d : ℝ) * s.card := by
      rcases hdense with hs | hs
      · exact hs
      · by_contra! hl
        obtain ⟨v, p, hp, hlp⟩ := exists_long_cycle_of_density H s (hG.mono_graph hh) hd hl
        exact (Nat.not_lt_of_ge (by omega : d ≤ p.length)) (hs v p hp)
    have hcost : ((edgeCount G : ℝ) - edgeCount H) / d ≤ 2 * (s.card : ℝ) := by
      apply (div_le_iff₀ (by exact_mod_cast (show 0 < d by omega) : (0 : ℝ) < d)).2
      rw [hc', mul_right_comm]
      exact sub_le_self _ (Nat.cast_nonneg _)|>.trans he
    have hp := Packed.sdiff_sup hh (hpack.mono hcost)
      (ih H (hG.mono_graph hh) (hc ▸ hsparse))
    convert hp using 1
    push_cast
    ring

theorem smallPowerBound : SmallPowerBound.{u} := by
  classical
  let K : ℝ := 2 * (100 / Real.log 2 + 1)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro V _ G s hG
  let n := s.card
  have hquad := twice_edgeCount_restrict_le G s
  rw [restrict_eq_self hG] at hquad
  by_cases hn0 : n = 0
  · have he : edgeCount G = 0 := by change 2 * edgeCount G ≤ n ^ 2 at hquad; simp [hn0] at hquad; omega
    have hs : s.card = 0 := hn0
    simpa [he, hs, Real.zero_rpow (by norm_num : (101 / 100 : ℝ) ≠ 0)] using Packed.singletons G
  let j := Nat.log 2 n
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  have hdlo : (2 : ℝ) ^ j ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn0
  have hdhi : (n : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
    have h := (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n).le
    rw [pow_succ, mul_comm] at h
    exact_mod_cast h
  have he : (edgeCount G : ℝ) ≤ (n : ℝ) * n := by
    have hq : (2 : ℝ) * edgeCount G ≤ (n : ℝ) ^ 2 := by exact_mod_cast hquad
    nlinarith only [hq, Nat.cast_nonneg (α := ℝ) (edgeCount G)]
  have he' : (edgeCount G : ℝ) ≤ 2 * (2 : ℝ) ^ j * (s.card : ℝ) :=
    he.trans (mul_le_mul_of_nonneg_right hdhi hn.le)
  apply (pack_dyadic j G s hG he').mono
  change 2 * ((j : ℝ) + 1) * (n : ℝ) ≤ K * (n : ℝ) ^ (101 / 100 : ℝ)
  have hjlog : (j : ℝ) * Real.log 2 ≤ Real.log n := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hdlo
  have hlogeps := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn (1 / 100 : ℝ))
  rw [Real.log_rpow hn] at hlogeps
  have hj' : (j : ℝ) ≤ (100 / Real.log 2) * (n : ℝ) ^ (1 / 100 : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    linarith only [hjlog, hlogeps]
  have hrp : 1 ≤ (n : ℝ) ^ (1 / 100 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have h1 : (j : ℝ) + 1 ≤ (100 / Real.log 2 + 1) * (n : ℝ) ^ (1 / 100 : ℝ) := by
    rw [add_mul, one_mul]
    linarith only [hj', hrp]
  rw [show (101 / 100 : ℝ) = 1 / 100 + 1 by norm_num, Real.rpow_add hn, Real.rpow_one]
  unfold K
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hn.le).trans_eq (by ring)

end Erdos184
