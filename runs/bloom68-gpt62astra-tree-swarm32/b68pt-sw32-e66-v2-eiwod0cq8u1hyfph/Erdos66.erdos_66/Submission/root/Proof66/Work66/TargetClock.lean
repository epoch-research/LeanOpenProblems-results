import Submission.Proof66.Work66.PrimeLayout

/-! Uniform target-size bounds in a late-stage band. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Scheduled
open Filter Real
open scoped Topology
variable {cost : ℕ → ℕ} {G : Grid cost} {L : Layout}

/-- All targets of a late stage have essentially the same log-size as its master period,
and in bounded-gap near stages the older raw quotient has sublinear entropy. -/
theorem target_range (h : Scheduled G L) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ i ≤ j, j ≤ i+d → ∀ n, L.N j ≤ n → n ≤ 2 * L.N (j+1) →
      L.T i ≤ L.T j ∧ L.T j ≤ log (n : ℝ) ∧ log (n:ℝ) - L.T i ≤ ε * L.T j := by
  have h1 := (h.near_entropy (d+5)).eventually_lt_const (by linarith : (0:ℝ)<ε/2)
  have h2 := L.T_tendsto.eventually_ge_atTop (2 * log 2 / ε)
  obtain ⟨I,hI⟩ := eventually_atTop.mp (h1.and (h2.and (eventually_ge_atTop 1)))
  filter_upwards [eventually_ge_atTop (I+d)] with j hj i hij hji n hnlo hnhi
  have h := hI i (by omega)
  have ht : 0 < L.T i := lt_of_lt_of_le (by exact_mod_cast h.2.2 : (0:ℝ) < i) (L.index_le_T i)
  have hb := (div_lt_iff₀ ht).mp h.1
  have hc := (div_le_iff₀ hε).mp h.2.1
  have hNi : L.N (j+1) = L.M (j+5) := rfl
  have hMj : L.M j ≤ n := (L.M_strictMono.monotone (show j ≤ j+4 by omega)).trans hnlo
  have hNpos : 0 < n := (L.M_pos j).trans_le hMj
  have hL : L.T j ≤ log (n:ℝ) := Real.log_le_log (by exact_mod_cast L.M_pos j) (by exact_mod_cast hMj)
  refine ⟨L.T_mono hij,hL,?_⟩
  have hu : log (n:ℝ) ≤ log 2 + L.T (i+(d+5)) := calc
    _ ≤ log ((2*L.N (j+1):ℕ):ℝ) := Real.log_le_log (by exact_mod_cast hNpos) (by exact_mod_cast hnhi)
    _ = log 2 + L.T (j+5) := by
      rw [hNi, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (L.M_pos _).ne')]
      rfl
    _ ≤ _ := add_le_add le_rfl (L.T_mono (show j+5 ≤ i+(d+5) by omega))
  apply le_trans _ (mul_le_mul_of_nonneg_left (L.T_mono hij) hε.le)
  linarith

lemma log_max_target (h : Scheduled G L) :
    ∀ᶠ j in atTop, Real.log (2 * L.N (j+1):ℝ) ≤ 2 * L.T j := by
  filter_upwards [h.target_range 0 (by norm_num : (0:ℝ)<1)] with j hj
  have hk : L.N j ≤ L.N (j+1) := L.N_strictMono.monotone (Nat.le_succ j)
  have hn := (hj j le_rfl (by omega) (2*L.N (j+1)) (by omega) le_rfl).2.2
  push_cast at hn
  linarith

end E66.Scheduled
