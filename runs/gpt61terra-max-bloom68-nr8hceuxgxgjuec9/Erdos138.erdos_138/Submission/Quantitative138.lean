import Submission.TailComplete138

/-!
# Quantitative lower bounds for van der Waerden numbers

The prime-window construction yields an explicit stretched-exponential error
in the normalized Berlekamp-scale lower bound. It also implies the eventual
integer bound `W(k) > (k - 2) * 2^(k - 1)`. These are exponential lower
bounds; they do not settle Erdős Problem 138.
-/

open Nat Filter
open scoped Topology

namespace Quantitative138

theorem tendsto_nat_log₂ : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop (2 ^ m)] with n hn
  exact Nat.le_log_of_pow_le (by omega) hn

theorem tendsto_double_log₂ : Tendsto (fun n => 2 * Nat.log 2 n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [tendsto_nat_log₂.eventually (eventually_ge_atTop m)] with n hn
  omega

lemma eventually_double_log_pow_le : ∀ᶠ n : ℕ in atTop,
    (2 * Nat.log 2 n) ^ 25 ≤ n := by
  have hl : (fun m : ℕ => (m : ℝ) ^ 25) =o[atTop] (fun m => (2 : ℝ) ^ m) :=
    isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 25 (by norm_num)
  have hbound : ∀ᶠ m : ℕ in atTop, (2 * m) ^ 25 ≤ 2 ^ m := by
    have hl2 := (Asymptotics.isLittleO_iff_nat_mul_le.mp hl) (2 ^ 25)
    filter_upwards [hl2] with m hm
    have hh : ((2 * m : ℕ) : ℝ) ^ 25 ≤ (2 : ℝ) ^ m := by
      have hnonneg : (0 : ℝ) ≤ (m : ℝ) ^ 25 := by positivity
      have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_nonneg hpow,
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, mul_pow] using hm
    exact_mod_cast hh
  have hlog := tendsto_nat_log₂.eventually hbound
  filter_upwards [hlog, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  exact hn.trans (Nat.pow_log_le_self 2 (by omega))


/-- Iterated integer square root: the parameter `5` gives a 32nd root. -/
def rootIter : ℕ → ℕ → ℕ
  | 0, n => n
  | j + 1, n => Nat.sqrt (rootIter j n)

lemma sqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop (m ^ 2)] with n hn
  exact Nat.le_sqrt'.mpr hn

lemma rootIter_atTop (j : ℕ) : Tendsto (rootIter j) atTop atTop := by
  induction j with
  | zero => exact tendsto_id
  | succ j ih =>
    change Tendsto (Nat.sqrt ∘ rootIter j) atTop atTop
    exact sqrt_atTop.comp ih

lemma rootIter_pow_le (j n : ℕ) : (rootIter j n) ^ (2 ^ j) ≤ n := by
  induction j with
  | zero => simp [rootIter]
  | succ j ih =>
    have hh : (rootIter (j + 1) n) ^ 2 ≤ rootIter j n := by
      simpa only [rootIter] using Nat.sqrt_le' (rootIter j n)
    calc
      (rootIter (j + 1) n) ^ (2 ^ (j + 1)) =
          ((rootIter (j + 1) n) ^ 2) ^ (2 ^ j) := by
        rw [Nat.pow_succ, mul_comm (2 ^ j) 2, pow_mul]
      _ ≤ (rootIter j n) ^ (2 ^ j) := Nat.pow_le_pow_left hh _
      _ ≤ n := ih

theorem eventually_near_power_root32 : ∀ᶠ n : ℕ in atTop,
    (1 - 2 * (1 / 2 : ℝ) ^ (rootIter 5 n)) * (n : ℝ) * (2 : ℝ) ^ n <
      (Erdos138.W (1 + n) : ℝ) := by
  have ht := (rootIter_atTop 5).eventually TailComplete138.near_power_at_scale
  have hpos := (rootIter_atTop 5).eventually (eventually_ge_atTop (1 : ℕ))
  filter_upwards [ht, hpos] with n hn hpos
  apply hn n
  have h1 : (rootIter 5 n) ^ 25 ≤ (rootIter 5 n) ^ 32 :=
    Nat.pow_le_pow_right hpos (by omega)
  exact h1.trans (by simpa using rootIter_pow_le 5 n)

theorem eventually_W_at_least_n_minus_one :
    ∀ᶠ n : ℕ in atTop, (n - 1) * 2 ^ n < Erdos138.W (1 + n) := by
  have hscale := tendsto_double_log₂.eventually TailComplete138.near_power_at_scale
  filter_upwards [hscale, eventually_double_log_pow_le,
    tendsto_nat_log₂.eventually (eventually_ge_atTop (2 : ℕ)),
    eventually_ge_atTop (1 : ℕ)] with n hs hnpow hlog hn1
  let l := Nat.log 2 n
  let t := 2 * l
  have hW := hs n hnpow
  have hnat_upper : n < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hnat_lower : 4 ≤ 2 ^ l := by
    have hh : 2 ^ 2 ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) hlog
    norm_num at hh ⊢
    exact hh
  have hreal_upper : (n : ℝ) ≤ 2 * (2 : ℝ) ^ l := by
    have hh : n ≤ 2 ^ (l + 1) := Nat.le_of_lt hnat_upper
    have hh' : (n : ℝ) ≤ (2 : ℝ) ^ (l + 1) := by exact_mod_cast hh
    simpa [pow_succ, mul_comm] using hh'
  have hreal_lower : (4 : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast hnat_lower
  have h_inv : (1 / 2 : ℝ) ^ t * ((2 : ℝ) ^ l) ^ 2 = 1 := by
    have h_inv' : (1 / 2 : ℝ) ^ t * (2 : ℝ) ^ t = 1 := by
      rw [← mul_pow]
      norm_num
    have ht : (2 : ℝ) ^ t = ((2 : ℝ) ^ l) ^ 2 := by
      dsimp [t]
      rw [mul_comm, pow_mul]
    rwa [ht] at h_inv'
  have h4a : 4 * (2 : ℝ) ^ l ≤ ((2 : ℝ) ^ l) ^ 2 := by
    have ha : (0 : ℝ) ≤ (2 : ℝ) ^ l := by positivity
    nlinarith
  have hinv_nonneg : 0 ≤ (1 / 2 : ℝ) ^ t := by positivity
  have h4ainv := mul_le_mul_of_nonneg_right h4a hinv_nonneg
  have hnu := mul_le_mul_of_nonneg_left hreal_upper (show 0 ≤ 2 * (1 / 2 : ℝ) ^ t by positivity)
  have herror : 2 * (1 / 2 : ℝ) ^ t * (n : ℝ) ≤ 1 := by
    nlinarith only [h4ainv, hnu, h_inv]
  have hcoeff : (n : ℝ) - 1 ≤ (1 - 2 * (1 / 2 : ℝ) ^ t) * (n : ℝ) := by
    nlinarith only [herror]
  have hcmp := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ (2 : ℝ) ^ n by positivity)
  have htarget : ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ n < (Erdos138.W (1 + n) : ℝ) := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      norm_cast
    rw [hcast]
    exact hcmp.trans_lt hW
  exact_mod_cast htarget

/-- A concise integer version of the strengthened eventual bound. -/
theorem eventually_berlekamp_minus_one :
    ∀ᶠ k : ℕ in atTop, (k - 2) * 2 ^ (k - 1) < Erdos138.W k := by
  have ht : Tendsto (fun k : ℕ => k - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (m + 1)] with k hk
    omega
  filter_upwards [ht.eventually eventually_W_at_least_n_minus_one,
    eventually_ge_atTop (1 : ℕ)] with k hk hk1
  have h1 : 1 + (k - 1) = k := by omega
  have h2 : (k - 1) - 1 = k - 2 := by omega
  simpa only [h1, h2] using hk

#print axioms eventually_near_power_root32
#print axioms eventually_W_at_least_n_minus_one
#print axioms eventually_berlekamp_minus_one
end Quantitative138
