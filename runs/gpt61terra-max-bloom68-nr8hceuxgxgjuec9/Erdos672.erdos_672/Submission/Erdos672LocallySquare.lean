import Submission.Erdos672BalancedMixed
import Mathlib.Tactic

/-!
# A positive rational hyperelliptic near-point at every prime at most 200

This file checks finite congruences for a positive primitive 110-term AP.  The
congruences imply that its product is a square in every Q_p for p ≤ 200 by
ordinary Hensel theory.  A separately checked valuation at 227 shows that it
is not a nontrivial global perfect power.  The p-adic square-root inference
is kernel-checked in the separate module `Submission.Erdos672PadicSquares`.
-/

open scoped BigOperators
namespace Erdos672LocallySquare

set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def localD : ℕ := 1311990762694252938503405785445177250995591

def localN : ℕ :=
  536219173132661866770838809676854875531214077650344799510376577877707045451202247290670967813652172615047566008425381014966442249881098283784262873413688167613601425518041487168804781935881945608197326210975539168000

def localF : ℕ := ∏ i ∈ Finset.range 110, (localN+i*localD)

def localM (p : ℕ) : ℕ :=
  if p < 110 then Erdos672BalancedMixed.centerExp p + Erdos672BalancedMixed.factorial109Exp p else 0

def localA (p : ℕ) : ℕ := if p = 2 then 3 else 1

theorem local_coprime : localN.Coprime localD := by
  norm_num [localN, localD, Nat.Coprime]

theorem local_crt_remainders : localN % localD = 1 ∧ localD % 227 = 111 ∧
    localN % 227 = 50 ∧ (localN+20*localD) % (227^2) = 227 := by
  norm_num [localN, localD]

theorem local_m_even (p : ℕ) (hp : p.Prime) : 2 ∣ localM p := by
  by_cases h : p < 110
  · simpa only [localM, if_pos h] using (Erdos672BalancedMixed.center_exp_gap_and_parity p hp h).2
  · simp [localM, h]

/-- At primes below 110 the (unexpanded) product is congruent to `p^M`
modulo `p^(M+A)`; `M` is even, and `A=3` at 2 and 1 otherwise. -/
theorem local_small_congruences (p : ℕ) (hp : p.Prime) (hpk : p < 110) :
    localF % p^(localM p + localA p) = p^(localM p) := by
  rw [localF, Finset.prod_nat_mod]
  interval_cases p
  all_goals try { norm_num at hp }
  all_goals norm_num [localM, localA, Erdos672BalancedMixed.centerExp,
    Erdos672BalancedMixed.factorial109Exp, Finset.prod_range_succ, localN, localD]

/-- All primes strictly between the length and 200 divide the step and
see the initial term as 1. -/
theorem local_large_step_properties (p : ℕ) (hp : p.Prime) (hlo : 110 < p) (hhi : p ≤ 200) :
    p ∣ localD ∧ localN % p = 1 := by
  interval_cases p
  all_goals try { norm_num at hp }
  all_goals norm_num [localN, localD, Nat.dvd_iff_mod_eq_zero]

theorem local_large_congruences (p : ℕ) (hp : p.Prime) (hlo : 110 < p) (hhi : p ≤ 200) :
    localF % p = 1 := by
  obtain ⟨hdiv, hn⟩ := local_large_step_properties p hp hlo hhi
  have hd : localD % p = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
  have hterm (i : ℕ) : (localN+i*localD) % p = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, hn, hd]
    simp [h1]
  have hprod : (∏ i ∈ Finset.range 110, ((localN+i*localD) % p)) = 1 :=
    Finset.prod_eq_one (fun i _ => hterm i)
  change (∏ i ∈ Finset.range 110, (localN+i*localD)) % p = 1
  rw [Finset.prod_nat_mod, hprod, h1]

/-- The unified congruence certificate for every prime at most 200. -/
theorem local_all_congruences (p : ℕ) (hp : p.Prime) (hpk : p ≤ 200) :
    localF % p^(localM p + localA p) = p^(localM p) := by
  by_cases h : p < 110
  · exact local_small_congruences p hp h
  · have hne : p ≠ 110 := by
      intro h'
      subst p
      norm_num at hp
    have hlo : 110 < p := by omega
    have h2 : p ≠ 2 := by omega
    simpa [localM, localA, h, h2] using local_large_congruences p hp hlo hpk

theorem local_positive : 0 < localN ∧ 0 < localD := by
  norm_num [localN, localD]

theorem localF_positive : 0 < localF := by
  dsimp [localF]
  apply Finset.prod_pos
  intro i hi
  have hn := local_positive.1
  omega

/-- A congruence to `p^m` modulo a higher power gives exact valuation `m`. -/
theorem valuation_of_power_remainder {p f m a : ℕ} (hp : p.Prime) (hf : f ≠ 0)
    (ha : 0 < a) (h : f % p^(m+a) = p^m) : padicValNat p f = m := by
  have hdiv : p^m ∣ f := by
    apply (Nat.dvd_mod_iff (pow_dvd_pow p (by omega : m ≤ m+a))).mp
    rw [h]
  have hnd : ¬p^(m+1) ∣ f := by
    intro hd
    have hh := (Nat.dvd_mod_iff (pow_dvd_pow p (by omega : m+1 ≤ m+a))).mpr hd
    rw [h] at hh
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hh
    omega
  exact Erdos672BalancedMixed.valuation_exact hp hf hdiv hnd

theorem local_exact_valuation (p : ℕ) (hp : p.Prime) (hpk : p ≤ 200) :
    padicValNat p localF = localM p := by
  apply valuation_of_power_remainder (a:=localA p) hp localF_positive.ne'
  · unfold localA
    split <;> omega
  · exact local_all_congruences p hp hpk

theorem local_balanced_valuations (p : ℕ) (hp : p.Prime) (hpk : p ≤ 200) :
    2 ∣ padicValNat p localF := by
  rw [local_exact_valuation p hp hpk]
  exact local_m_even p hp

theorem local_step_factorization :
    localD = 113*127*131*137*139*149*151*157*163*167*173*179*181*191*193*197*199*211*223 := by
  norm_num [localD]

theorem local_59_val : padicValNat 59 (localN+10*localD) = 3 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num) (by norm_num [localN, localD])
  · norm_num [localN, localD, Nat.dvd_iff_mod_eq_zero]
  · norm_num [localN, localD, Nat.dvd_iff_mod_eq_zero]

theorem local_61_val : padicValNat 61 (localN+11*localD) = 3 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num) (by norm_num [localN, localD])
  · norm_num [localN, localD, Nat.dvd_iff_mod_eq_zero]
  · norm_num [localN, localD, Nat.dvd_iff_mod_eq_zero]

theorem local_227_val : padicValNat 227 (localN+20*localD) = 1 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num) (by norm_num [localN, localD])
  · norm_num [localN, localD, Nat.dvd_iff_mod_eq_zero]
  · norm_num [localN, localD, Nat.dvd_iff_mod_eq_zero]

theorem local_row_59 (i : ℕ) (hi : i < 110) :
    padicValNat 59 (localN+i*localD) = if i=10 then 3 else if i=69 then 1 else 0 := by
  have hnd : ¬59 ∣ localD := by norm_num [localD, Nat.dvd_iff_mod_eq_zero]
  have h := Erdos672AnchorCut.short_prime_row (n:=localN) (d:=localD) (k:=110)
    (p:=59) (j:=10) (e:=3) (by norm_num [localN]) (by norm_num [localD])
    (by norm_num) (by norm_num) hnd (by norm_num) local_59_val (by norm_num) i hi
  have hdist : Nat.dist i 10 = 59 ↔ i = 69 := by unfold Nat.dist; omega
  simpa [hdist] using h

theorem local_row_61 (i : ℕ) (hi : i < 110) :
    padicValNat 61 (localN+i*localD) = if i=11 then 3 else if i=72 then 1 else 0 := by
  have hnd : ¬61 ∣ localD := by norm_num [localD, Nat.dvd_iff_mod_eq_zero]
  have h := Erdos672AnchorCut.short_prime_row (n:=localN) (d:=localD) (k:=110)
    (p:=61) (j:=11) (e:=3) (by norm_num [localN]) (by norm_num [localD])
    (by norm_num) (by norm_num) hnd (by norm_num) local_61_val (by norm_num) i hi
  have hdist : Nat.dist i 11 = 61 ↔ i = 72 := by unfold Nat.dist; omega
  simpa [hdist] using h

/-- Neither of the two nonzero squareclass rows can share an anchor, even
allowing all possible labels of each row. -/
theorem local_no_common_anchor (j : ℕ) (hj : j < 110) :
    ¬ ((∀ i < 110, Erdos672PrimeRows.valuationRow 59 localN localD 2 i =
        Erdos672PrimeRows.distanceRow 59 110 2 j i) ∧
       (∀ i < 110, Erdos672PrimeRows.valuationRow 61 localN localD 2 i =
        Erdos672PrimeRows.distanceRow 61 110 2 j i)) := by
  rintro ⟨h59, h61⟩
  have hj59 : j=10 ∨ j=69 := by
    by_contra! hbad
    have hne : (10 : ℕ) ≠ j := by omega
    have hdistpos : 0 < Nat.dist 10 j := Nat.dist_pos_of_ne hne
    have hdistlt : Nat.dist 10 j < 2*59 := by unfold Nat.dist; omega
    have hdistne : Nat.dist 10 j ≠ 59 := by unfold Nat.dist; omega
    have hv : padicValNat 59 (Nat.dist 10 j) = 0 := by
      rw [Erdos672AnchorCut.short_distance_valuation (by norm_num) hdistpos hdistlt]
      simp [hdistne]
    have h := h59 10 (by norm_num)
    simp only [Erdos672PrimeRows.valuationRow, Erdos672PrimeRows.distanceRow,
      if_neg hne, local_59_val, hv] at h
    have hdiv : (2 : ℕ) ∣ 3 := (ZMod.natCast_eq_zero_iff 3 2).mp h
    norm_num at hdiv
  have hj61 : j=11 ∨ j=72 := by
    by_contra! hbad
    have hne : (11 : ℕ) ≠ j := by omega
    have hdistpos : 0 < Nat.dist 11 j := Nat.dist_pos_of_ne hne
    have hdistlt : Nat.dist 11 j < 2*61 := by unfold Nat.dist; omega
    have hdistne : Nat.dist 11 j ≠ 61 := by unfold Nat.dist; omega
    have hv : padicValNat 61 (Nat.dist 11 j) = 0 := by
      rw [Erdos672AnchorCut.short_distance_valuation (by norm_num) hdistpos hdistlt]
      simp [hdistne]
    have h := h61 11 (by norm_num)
    simp only [Erdos672PrimeRows.valuationRow, Erdos672PrimeRows.distanceRow,
      if_neg hne, local_61_val, hv] at h
    have hdiv : (2 : ℕ) ∣ 3 := (ZMod.natCast_eq_zero_iff 3 2).mp h
    norm_num at hdiv
  omega

theorem local_product_227 : padicValNat 227 localF = 1 := by
  rw [localF, Erdos672AnchorCut.ap_product_valuation (by norm_num [localN]) (by norm_num : Nat.Prime 227)]
  have hnd : ¬227 ∣ localD := by norm_num [localD, Nat.dvd_iff_mod_eq_zero]
  exact Erdos672BalancedMixed.large_prime_sum (by norm_num [localN]) (by norm_num [localD])
    (by norm_num) hnd (by norm_num) (by norm_num) (by norm_num) local_227_val

theorem local_example_not_power (l z : ℕ) (hl : 1 < l) : localF ≠ z^l := by
  intro hprod
  have hsum := Erdos672AnchorCut.power_forces_sum_dvd
    (n:=localN) (by norm_num [localN]) (by norm_num : Nat.Prime 227) (by simpa [localF] using hprod)
  have hv : (∑ i ∈ Finset.range 110, padicValNat 227 (localN+i*localD)) = 1 := by
    rw [← Erdos672AnchorCut.ap_product_valuation (by norm_num [localN]) (by norm_num : Nat.Prime 227)]
    exact local_product_227
  rw [hv] at hsum
  have : l ≤ 1 := Nat.le_of_dvd (by decide) hsum
  omega

#print axioms local_positive
#print axioms localF_positive
#print axioms valuation_of_power_remainder
#print axioms local_exact_valuation
#print axioms local_balanced_valuations
#print axioms local_step_factorization
#print axioms local_row_59
#print axioms local_row_61
#print axioms local_no_common_anchor
#print axioms local_product_227
#print axioms local_example_not_power
#print axioms local_large_step_properties
#print axioms local_large_congruences
#print axioms local_all_congruences
#print axioms local_coprime
#print axioms local_crt_remainders
#print axioms local_m_even
#print axioms local_small_congruences

end Erdos672LocallySquare
