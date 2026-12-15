import Submission.Erdos672LocallySquare
import Mathlib.Tactic

/-!
# Exact congruences for a primitive 111-term cubic near-point

The product is a cube in all ℚ_p with p ≤ 200 by a separately formalized
Hensel argument.  It has valuation 1 at 227 and is not a global perfect power.
The 59- and 61-rows have incompatible centers.  This is not a witness.
-/

open scoped BigOperators
namespace Erdos672LocallyCubic

set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def cubicD : ℕ := Erdos672LocallySquare.localD

def cubicN : ℕ :=
  5852791479235090912941975988224566296572291784009978047250869953713748790681913164050023391386465614940061113173585761479597560084165228475438471434180200222149197013409739185026792860740629333387556309085827520000

def cubicF : ℕ := ∏ i ∈ Finset.range 111, (cubicN+i*cubicD)

def cubicM (p : ℕ) : ℕ :=
  if p ≥ 111 then 0 else if p=2 then 114 else if p=3 then 60 else
  if p=5 then 30 else if p=7 then 21 else if p=11 ∨ p=13 then 12 else
  if p=17 ∨ p=19 then 9 else if p<59 then 6 else 3

def cubicA (p : ℕ) : ℕ := if p = 3 then 3 else 1

theorem cubic_positive : 0 < cubicN ∧ 0 < cubicD := by
  norm_num [cubicN, cubicD, Erdos672LocallySquare.localD]

theorem cubic_coprime : cubicN.Coprime cubicD := by
  norm_num [cubicN, cubicD, Erdos672LocallySquare.localD, Nat.Coprime]

theorem cubic_one_mod_step : cubicN % cubicD = 1 := by
  norm_num [cubicN, cubicD, Erdos672LocallySquare.localD]

theorem cubic_crt_remainders : cubicD % 227 = 111 ∧ cubicN % 227 = 50 ∧
    (cubicN+20*cubicD) % (227^2) = 227 := by
  norm_num [cubicN, cubicD, Erdos672LocallySquare.localD]

theorem cubic_m_div_three (p : ℕ) : 3 ∣ cubicM p := by
  unfold cubicM
  split_ifs <;> norm_num

theorem cubic_small_congruences (p : ℕ) (hp : p.Prime) (hpk : p < 111) :
    cubicF % p^(cubicM p + cubicA p) = p^(cubicM p) := by
  rw [cubicF, Finset.prod_nat_mod]
  interval_cases p
  all_goals try { norm_num at hp }
  all_goals norm_num [cubicM, cubicA, Finset.prod_range_succ, cubicN, cubicD,
    Erdos672LocallySquare.localD]

theorem cubic_large_step_properties (p : ℕ) (hp : p.Prime) (hlo : 111 < p) (hhi : p ≤ 200) :
    p ∣ cubicD ∧ cubicN % p = 1 := by
  interval_cases p
  all_goals try { norm_num at hp }
  all_goals norm_num [cubicN, cubicD, Erdos672LocallySquare.localD, Nat.dvd_iff_mod_eq_zero]

theorem cubic_large_congruences (p : ℕ) (hp : p.Prime) (hlo : 111 < p) (hhi : p ≤ 200) :
    cubicF % p = 1 := by
  obtain ⟨hdiv, hn⟩ := cubic_large_step_properties p hp hlo hhi
  have hd : cubicD % p = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
  have hterm (i : ℕ) : (cubicN+i*cubicD) % p = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, hn, hd]
    simp [h1]
  have hprod : (∏ i ∈ Finset.range 111, ((cubicN+i*cubicD) % p)) = 1 :=
    Finset.prod_eq_one (fun i _ => hterm i)
  change (∏ i ∈ Finset.range 111, (cubicN+i*cubicD)) % p = 1
  rw [Finset.prod_nat_mod, hprod, h1]

theorem cubic_all_congruences (p : ℕ) (hp : p.Prime) (hpk : p ≤ 200) :
    cubicF % p^(cubicM p + cubicA p) = p^(cubicM p) := by
  by_cases h : p < 111
  · exact cubic_small_congruences p hp h
  · have hne : p ≠ 111 := by
      intro h'
      subst p
      norm_num at hp
    have hlo : 111 < p := by omega
    have h3 : p ≠ 3 := by omega
    simpa [cubicM, cubicA, show 111 ≤ p by omega, h3] using
      cubic_large_congruences p hp hlo hpk

theorem cubicF_positive : 0 < cubicF := by
  dsimp [cubicF]
  apply Finset.prod_pos
  intro i hi
  have hn := cubic_positive.1
  omega

theorem cubic_exact_valuation (p : ℕ) (hp : p.Prime) (hpk : p ≤ 200) :
    padicValNat p cubicF = cubicM p := by
  apply Erdos672LocallySquare.valuation_of_power_remainder (a:=cubicA p) hp cubicF_positive.ne'
  · unfold cubicA
    split <;> omega
  · exact cubic_all_congruences p hp hpk

theorem cubic_59_val : padicValNat 59 (cubicN+10*cubicD) = 2 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num)
    (by norm_num [cubicN, cubicD, Erdos672LocallySquare.localD])
  · norm_num [cubicN, cubicD, Erdos672LocallySquare.localD, Nat.dvd_iff_mod_eq_zero]
  · norm_num [cubicN, cubicD, Erdos672LocallySquare.localD, Nat.dvd_iff_mod_eq_zero]

theorem cubic_61_val : padicValNat 61 (cubicN+11*cubicD) = 2 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num)
    (by norm_num [cubicN, cubicD, Erdos672LocallySquare.localD])
  · norm_num [cubicN, cubicD, Erdos672LocallySquare.localD, Nat.dvd_iff_mod_eq_zero]
  · norm_num [cubicN, cubicD, Erdos672LocallySquare.localD, Nat.dvd_iff_mod_eq_zero]

theorem cubic_227_val : padicValNat 227 (cubicN+20*cubicD) = 1 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num)
    (by norm_num [cubicN, cubicD, Erdos672LocallySquare.localD])
  · norm_num [cubicN, cubicD, Erdos672LocallySquare.localD, Nat.dvd_iff_mod_eq_zero]
  · norm_num [cubicN, cubicD, Erdos672LocallySquare.localD, Nat.dvd_iff_mod_eq_zero]

theorem cubic_row_59 (i : ℕ) (hi : i < 111) :
    padicValNat 59 (cubicN+i*cubicD) = if i=10 then 2 else if i=69 then 1 else 0 := by
  have hnd : ¬59 ∣ cubicD := by
    norm_num [cubicD, Erdos672LocallySquare.localD, Nat.dvd_iff_mod_eq_zero]
  have h := Erdos672AnchorCut.short_prime_row (n:=cubicN) (d:=cubicD) (k:=111)
    (p:=59) (j:=10) (e:=2) cubic_positive.1 cubic_positive.2
    (by norm_num) (by norm_num) hnd (by norm_num) cubic_59_val (by norm_num) i hi
  have hdist : Nat.dist i 10 = 59 ↔ i = 69 := by unfold Nat.dist; omega
  simpa [hdist] using h

theorem cubic_row_61 (i : ℕ) (hi : i < 111) :
    padicValNat 61 (cubicN+i*cubicD) = if i=11 then 2 else if i=72 then 1 else 0 := by
  have hnd : ¬61 ∣ cubicD := by
    norm_num [cubicD, Erdos672LocallySquare.localD, Nat.dvd_iff_mod_eq_zero]
  have h := Erdos672AnchorCut.short_prime_row (n:=cubicN) (d:=cubicD) (k:=111)
    (p:=61) (j:=11) (e:=2) cubic_positive.1 cubic_positive.2
    (by norm_num) (by norm_num) hnd (by norm_num) cubic_61_val (by norm_num) i hi
  have hdist : Nat.dist i 11 = 61 ↔ i = 72 := by unfold Nat.dist; omega
  simpa [hdist] using h

theorem cubic_no_common_anchor (j : ℕ) (hj : j < 111) :
    ¬ ((∀ i < 111, Erdos672PrimeRows.valuationRow 59 cubicN cubicD 3 i =
        Erdos672PrimeRows.distanceRow 59 111 3 j i) ∧
       (∀ i < 111, Erdos672PrimeRows.valuationRow 61 cubicN cubicD 3 i =
        Erdos672PrimeRows.distanceRow 61 111 3 j i)) := by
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
      if_neg hne, cubic_59_val, hv] at h
    have hdiv : (3 : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 3).mp h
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
      if_neg hne, cubic_61_val, hv] at h
    have hdiv : (3 : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 3).mp h
    norm_num at hdiv
  omega

theorem cubic_product_227 : padicValNat 227 cubicF = 1 := by
  rw [cubicF, Erdos672AnchorCut.ap_product_valuation cubic_positive.1 (by norm_num : Nat.Prime 227)]
  have hnd : ¬227 ∣ cubicD := by
    norm_num [cubicD, Erdos672LocallySquare.localD, Nat.dvd_iff_mod_eq_zero]
  exact Erdos672BalancedMixed.large_prime_sum cubic_positive.1 cubic_positive.2
    (by norm_num) hnd (by norm_num) (by norm_num) (by norm_num) cubic_227_val

theorem cubic_example_not_power (l z : ℕ) (hl : 1 < l) : cubicF ≠ z^l := by
  intro hprod
  have hsum := Erdos672AnchorCut.power_forces_sum_dvd
    (n:=cubicN) cubic_positive.1 (by norm_num : Nat.Prime 227) (by simpa [cubicF] using hprod)
  have hv : (∑ i ∈ Finset.range 111, padicValNat 227 (cubicN+i*cubicD)) = 1 := by
    rw [← Erdos672AnchorCut.ap_product_valuation cubic_positive.1 (by norm_num : Nat.Prime 227)]
    exact cubic_product_227
  rw [hv] at hsum
  have : l ≤ 1 := Nat.le_of_dvd (by decide) hsum
  omega

#print axioms cubic_positive
#print axioms cubic_coprime
#print axioms cubic_one_mod_step
#print axioms cubic_crt_remainders
#print axioms cubic_m_div_three
#print axioms cubic_small_congruences
#print axioms cubic_large_step_properties
#print axioms cubic_all_congruences
#print axioms cubic_exact_valuation
#print axioms cubic_row_59
#print axioms cubic_row_61
#print axioms cubic_no_common_anchor
#print axioms cubic_product_227
#print axioms cubic_example_not_power

end Erdos672LocallyCubic
