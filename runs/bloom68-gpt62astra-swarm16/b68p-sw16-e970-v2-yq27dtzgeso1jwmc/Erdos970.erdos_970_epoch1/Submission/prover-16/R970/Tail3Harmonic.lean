import Mathlib

/-! # Reciprocal mass of at most `k` primes above the filled cutoff

One Chebyshev dyad costs at most `4 / log k`. We include the endpoint `p = k`.
After `⌈4 log log k⌉` dyads the remaining primes each cost at most
`1 / (k log² k)`, so no information about the magnitudes of the largest
selected primes is needed. -/

namespace Erdos970.Tail3
open Finset Real Filter
noncomputable section

private theorem dyad {k t : ℕ} (hk : 1 < k) (ht : k ≤ t) (S : Finset ℕ)
    (hs : ∀ p ∈ S, t ≤ p ∧ p < 2*t ∧ p.Prime) :
    ∑ p ∈ S, 1/(p : ℝ) ≤ 4 / log k := by
  have hK : (1 : ℝ) < k := by exact_mod_cast hk
  have hL := log_pos hK
  have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hmass : (∑ p ∈ S, 1/(p : ℝ)) * log k * t ≤ ∑ p ∈ S, log p := by
    rw [mul_assoc, sum_mul]
    apply sum_le_sum
    intro p hp
    obtain ⟨htp, _, hpr⟩ := hs p hp
    have htp' : (t : ℝ) ≤ p := Nat.cast_le.mpr htp
    have hlog := log_le_log (zero_lt_one.trans hK) (Nat.cast_le.mpr (ht.trans htp))
    calc _ ≤ (1/(p : ℝ)) * (log p * p) := by gcongr
         _ = _ := by field_simp [Nat.cast_ne_zero.mpr hpr.ne_zero]
  have hsub : S ⊆ (2*t).primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(hs p hp).2.1.le, (hs p hp).2.2⟩
  have hsum : ∑ p ∈ S, log p ≤ Chebyshev.theta (2*t : ℕ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => log_natCast_nonneg p)
  have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) (2*t))
  have h4 : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (le_div_iff₀ hL).mpr
  apply (mul_le_mul_iff_left₀ ht').mp
  have hh := (hmass.trans hsum).trans htheta
  push_cast at hh
  linarith only [hh, mul_le_mul_of_nonneg_right h4 (show 0 ≤ 2*(t : ℝ) by positivity)]

/-- Uniform over arbitrary subsets of the dyadic band, not just all the primes. -/
theorem reciprocal_dyads {k : ℕ} (hk : 1 < k) (j : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, k ≤ p ∧ p < 2^j*k ∧ p.Prime) :
    ∑ p ∈ S, 1/(p : ℝ) ≤ (j : ℝ) * (4/log k) := by
  induction j generalizing S with
  | zero =>
    have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨h1,h2,_⟩ := hs p hp; simp at h2; omega
    simp [hS]
  | succ j ih =>
    let t := 2^j*k
    have ht : k ≤ t := le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ (by decide))
    have hlow := ih (S.filter (· < t)) (fun p hp => by
      obtain ⟨hS,hp'⟩ := mem_filter.mp hp
      exact ⟨(hs p hS).1, hp', (hs p hS).2.2⟩)
    have hupp := dyad hk ht (S.filter (fun p => ¬p < t)) (fun p hp => by
      obtain ⟨hS,hp'⟩ := mem_filter.mp hp
      refine ⟨le_of_not_gt hp', ?_, (hs p hS).2.2⟩
      simpa [t, pow_succ', mul_assoc] using (hs p hS).2.1)
    rw [← sum_filter_add_sum_filter_not S (· < t)]
    simpa only [Nat.cast_succ, add_mul, one_mul] using add_le_add hlow hupp

/-- `k` distinct selected primes `≥ k` have reciprocal mass at most
`21 log(log k) / log k` once the logarithms are at least one. -/
theorem selected_reciprocals {k : ℕ} (hk : 1 < k) (hL : 1 ≤ log k)
    (hLL : 1 ≤ log (log k)) (S : Finset ℕ) (hcard : S.card ≤ k)
    (hs : ∀ p ∈ S, k ≤ p ∧ p.Prime) :
    ∑ p ∈ S, 1/(p : ℝ) ≤ 21 * log (log k) / log k := by
  let L := log (k : ℝ)
  let j := ⌈4 * log L⌉₊
  let t := 2^j * k
  have hK : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  change 1 ≤ log L at hLL
  have hjlo : 4 * log L ≤ j := Nat.le_ceil _
  have hjhi : (j : ℝ) ≤ 5 * log L := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 4 * log L by linarith)
    change (j : ℝ) < _ at h
    linarith
  have hpow : L^2 ≤ (2 : ℝ)^j := by
    apply (log_le_log_iff (sq_pos_of_pos hL0) (by positivity)).mp
    rw [log_pow, log_pow]
    have hh : (1/2 : ℝ) ≤ log 2 := by linarith only [Real.log_two_gt_d9]
    have hh' := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) j)
    norm_num
    linarith only [hjlo, hh']
  have ht : (k : ℝ)*L^2 ≤ t := by
    dsimp [t]; push_cast
    simpa only [mul_comm (k : ℝ)] using mul_le_mul_of_nonneg_right hpow hK.le
  have hlo := reciprocal_dyads hk j (S.filter (· < t)) (fun p hp => by
    obtain ⟨hS,hp'⟩ := mem_filter.mp hp
    exact ⟨(hs p hS).1,hp',(hs p hS).2⟩)
  have hlo' : ∑ p ∈ S.filter (· < t), 1/(p : ℝ) ≤ 20 * log L / L := hlo.trans (calc
    (j : ℝ) * (4 / L) ≤ (5 * log L) * (4 / L) := by gcongr
    _ = _ := by ring)
  let T := S.filter (fun p => ¬ p < t)
  have hcost := sum_le_card_nsmul T (fun p : ℕ => 1/(p : ℝ)) (1 / ((k : ℝ)*L^2)) (by
    intro p hp
    have htp : t ≤ p := le_of_not_gt (mem_filter.mp hp).2
    exact one_div_le_one_div_of_le (by positivity) (ht.trans (Nat.cast_le.mpr htp)))
  have hTc : (T.card : ℝ) ≤ k := by exact_mod_cast (card_filter_le ..).trans hcard
  have hhi : ∑ p ∈ T, 1/(p : ℝ) ≤ log L / L := calc
    _ ≤ (T.card : ℝ) * (1/((k : ℝ)*L^2)) := by simpa only [nsmul_eq_mul] using hcost
    _ ≤ (k : ℝ) * (1/((k : ℝ)*L^2)) := by gcongr
    _ = 1 / L^2 := by field_simp
    _ ≤ 1 / L := one_div_le_one_div_of_le hL0 (le_self_pow₀ hL (by decide))
    _ ≤ log L / L := by gcongr
  rw [← sum_filter_add_sum_filter_not S (· < t)]
  change _ ≤ 21 * log L / L
  exact (add_le_add hlo' hhi).trans_eq (by ring)

end
end Erdos970.Tail3
