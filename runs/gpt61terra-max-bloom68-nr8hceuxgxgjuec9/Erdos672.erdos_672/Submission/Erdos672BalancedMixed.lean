import Submission.Erdos672FactorialSecond
import Mathlib.Tactic

/-!
# A balanced mixed-center CRT near-miss

This is **not** an Erdős counterexample.  For this positive primitive
110-term progression, all primes below 110 have even total valuation, and
there is no common center for two nonzero squareclass rows.  The prime 113,
above the length, occurs to valuation exactly one and rules out *any*
nontrivial perfect power.
-/

open scoped BigOperators
namespace Erdos672BalancedMixed

set_option maxHeartbeats 10000000
set_option maxRecDepth 4096

/-- An exact valuation from divisibility by one power but not the next. -/
theorem valuation_exact {p x e : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (hd : p^e ∣ x) (hnd : ¬p^(e+1) ∣ x) : padicValNat p x = e := by
  let : Fact p.Prime := ⟨hp⟩
  have hlow : e ≤ padicValNat p x := (padicValNat_dvd_iff_le hx).mp hd
  have hhigh : ¬ e+1 ≤ padicValNat p x := by
    intro h
    exact hnd ((padicValNat_dvd_iff_le hx).mpr h)
  omega

/-- When the first term has a higher valuation than all index gaps, its row
has distance valuations, and the total is `e+v_p((k-1)!)`. -/
theorem center_zero_sum {n d k p e : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hk : 0 < k) (hp : p.Prime) (hpnd : ¬p ∣ d)
    (hcent : padicValNat p n = e) (hpow : k ≤ p^e) :
    (∑ i ∈ Finset.range k, padicValNat p (n+i*d)) =
      e + padicValNat p (k-1).factorial := by
  let : Fact p.Prime := ⟨hp⟩
  have hrow (i : ℕ) (hi : i < k) (hi0 : 0 < i) :
      padicValNat p (n+i*d) = padicValNat p i := by
    have hlt : padicValNat p i < e := by
      by_contra! hge
      have hdiv : p^e ∣ i := (padicValNat_dvd_iff_le hi0.ne').mpr hge
      have hle := Nat.le_of_dvd hi0 hdiv
      omega
    have hsmall : padicValNat p (Nat.dist i 0) < padicValNat p (n+0*d) := by
      simpa only [Nat.dist_zero_right, Nat.zero_mul, Nat.add_zero, hcent] using hlt
    have h := Erdos672FactorialSecond.off_center_of_distance_lt
      (n:=n) (d:=d) (p:=p) (i:=i) (j:=0) hn hd hp hpnd (by omega) hsmall
    simpa only [Nat.dist_zero_right] using h
  have hs : (∑ i ∈ Finset.range (k-1), padicValNat p (n+(1+i)*d)) =
      ∑ i ∈ Finset.range (k-1), padicValNat p (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simpa [Nat.add_comm] using hrow (1+i) (by omega) (by omega)
  have hsplit : k=1+(k-1) := by omega
  calc
    (∑ i ∈ Finset.range k, padicValNat p (n+i*d)) =
      (∑ i ∈ Finset.range 1, padicValNat p (n+i*d)) +
        (∑ i ∈ Finset.range (k-1), padicValNat p (n+(1+i)*d)) := by
      conv_lhs => rw [hsplit, Finset.sum_range_add]
    _ = e + padicValNat p (k-1).factorial := by
      rw [hs, ← Erdos672FactorialSecond.factorial_valuation_sum hp]
      simp [hcent]

/-- A prime larger than the length can divide only one term. -/
theorem large_prime_sum {n d k p e j : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hp : p.Prime) (hpnd : ¬p ∣ d)
    (hpk : k < p) (hj : j < k) (he : 0 < e)
    (hcent : padicValNat p (n+j*d) = e) :
    (∑ i ∈ Finset.range k, padicValNat p (n+i*d)) = e := by
  have hrow (i : ℕ) (hi : i < k) :
      padicValNat p (n+i*d) = if i=j then e else 0 := by
    by_cases hij : i=j
    · simpa [hij] using hcent
    · have hdistpos : 0 < Nat.dist i j := Nat.dist_pos_of_ne hij
      have hdistlt : Nat.dist i j < p := by unfold Nat.dist; omega
      have hdistv : padicValNat p (Nat.dist i j) = 0 :=
        padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hdistpos hdistlt)
      have hsmall : padicValNat p (Nat.dist i j) < padicValNat p (n+j*d) := by
        rw [hdistv, hcent]; omega
      have h := Erdos672FactorialSecond.off_center_of_distance_lt hn hd hp hpnd hij hsmall
      simpa [hij, hdistv] using h
  calc
    (∑ i ∈ Finset.range k, padicValNat p (n+i*d)) =
        ∑ i ∈ Finset.range k, (if i=j then e else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hrow i (Finset.mem_range.mp hi)
    _ = e := by simp [hj]

def balancedD : ℕ := 182415129792378419

def balancedN : ℕ :=
  861812440515016226625655965489841098355149978561937818241936405168325164828873861360433227521850847181359287226832569865801663682717883115531819824362607192911509715528120627393231885152000

theorem balanced_coprime : balancedN.Coprime balancedD := by
  norm_num [balancedN, balancedD, Nat.Coprime]

/-- The selected center-zero valuations and the valuations of 109!. -/
def centerExp (p : ℕ) : ℕ :=
  if p=2 then 8 else if p=3 then 5 else
  if p=5 ∨ p=7 ∨ p=11 ∨ p=19 ∨ p=29 ∨ p=31 ∨ 59 ≤ p then 3 else 2

def factorial109Exp (p : ℕ) : ℕ :=
  if p=2 then 104 else if p=3 then 53 else if p=5 then 25 else
  if p=7 then 17 else if p=11 then 9 else if p=13 then 8 else
  if p=17 then 6 else if p=19 then 5 else if p=23 then 4 else
  if p=29 ∨ p=31 then 3 else if p<59 then 2 else 1

theorem factorial109_value : (109 : ℕ).factorial =
    144385958320249358220488210246279753379312820313396029159834075622223337844983482099636001195615259277084033387619818092804737714758384244334160217374720000000000000000000000000 := by
  norm_num [Nat.factorial]

/-- Computed once, with divisibility certificates checked by `norm_num`. -/
theorem factorial109_val (p : ℕ) (hp : p.Prime) (hpk : p < 110) :
    padicValNat p (109 : ℕ).factorial = factorial109Exp p := by
  apply valuation_exact hp (Nat.factorial_ne_zero _)
  · rw [factorial109_value]
    interval_cases p
    all_goals try { norm_num at hp }
    all_goals norm_num [factorial109Exp, Nat.dvd_iff_mod_eq_zero]
  · rw [factorial109_value]
    interval_cases p
    all_goals try { norm_num at hp }
    all_goals norm_num [factorial109Exp, Nat.dvd_iff_mod_eq_zero]

/-- Except for the two deliberately moved centers, every small prime has the
specified exact valuation at the first term. -/
theorem balanced_center_zero_val (p : ℕ) (hp : p.Prime) (hpk : p < 110)
    (h59 : p ≠ 59) (h61 : p ≠ 61) : padicValNat p balancedN = centerExp p := by
  apply valuation_exact hp (by norm_num [balancedN])
  · interval_cases p
    all_goals try { norm_num at hp }
    all_goals try { norm_num at h59 }
    all_goals try { norm_num at h61 }
    all_goals norm_num [centerExp, balancedN, Nat.dvd_iff_mod_eq_zero]
  · interval_cases p
    all_goals try { norm_num at hp }
    all_goals try { norm_num at h59 }
    all_goals try { norm_num at h61 }
    all_goals norm_num [centerExp, balancedN, Nat.dvd_iff_mod_eq_zero]

theorem balanced_no_small_prime_in_step (p : ℕ) (hp : p.Prime) (hpk : p < 110) :
    ¬p ∣ balancedD := by
  interval_cases p
  all_goals try { norm_num at hp }
  all_goals norm_num [balancedD, Nat.dvd_iff_mod_eq_zero]

theorem center_exp_gap_and_parity (p : ℕ) (hp : p.Prime) (hpk : p < 110) :
    110 ≤ p^(centerExp p) ∧ 2 ∣ centerExp p + factorial109Exp p := by
  interval_cases p
  all_goals try { norm_num at hp }
  all_goals norm_num [centerExp, factorial109Exp]

theorem balanced_step_factorization :
    balancedD = 127*131*137*139*149*151*157*163 ∧
    (127 : ℕ).Prime ∧ (131 : ℕ).Prime ∧ (137 : ℕ).Prime ∧
    (139 : ℕ).Prime ∧ (149 : ℕ).Prime ∧ (151 : ℕ).Prime ∧
    (157 : ℕ).Prime ∧ (163 : ℕ).Prime := by
  norm_num [balancedD]

theorem balanced_59_val : padicValNat 59 (balancedN+10*balancedD) = 3 := by
  apply valuation_exact (by norm_num) (by norm_num [balancedN, balancedD])
  · norm_num [balancedN, balancedD, Nat.dvd_iff_mod_eq_zero]
  · norm_num [balancedN, balancedD, Nat.dvd_iff_mod_eq_zero]

theorem balanced_61_val : padicValNat 61 (balancedN+11*balancedD) = 3 := by
  apply valuation_exact (by norm_num) (by norm_num [balancedN, balancedD])
  · norm_num [balancedN, balancedD, Nat.dvd_iff_mod_eq_zero]
  · norm_num [balancedN, balancedD, Nat.dvd_iff_mod_eq_zero]

theorem balanced_113_val : padicValNat 113 (balancedN+20*balancedD) = 1 := by
  apply valuation_exact (by norm_num) (by norm_num [balancedN, balancedD])
  · norm_num [balancedN, balancedD, Nat.dvd_iff_mod_eq_zero]
  · norm_num [balancedN, balancedD, Nat.dvd_iff_mod_eq_zero]

theorem balanced_row_59 (i : ℕ) (hi : i < 110) :
    padicValNat 59 (balancedN+i*balancedD) = if i=10 then 3 else if i=69 then 1 else 0 := by
  have hnd : ¬59 ∣ balancedD := by norm_num [balancedD, Nat.dvd_iff_mod_eq_zero]
  have h := Erdos672AnchorCut.short_prime_row (n:=balancedN) (d:=balancedD) (k:=110)
    (p:=59) (j:=10) (e:=3) (by norm_num [balancedN]) (by norm_num [balancedD])
    (by norm_num) (by norm_num) hnd (by norm_num) balanced_59_val (by norm_num) i hi
  have hdist : Nat.dist i 10 = 59 ↔ i = 69 := by unfold Nat.dist; omega
  simpa [hdist] using h

theorem balanced_row_61 (i : ℕ) (hi : i < 110) :
    padicValNat 61 (balancedN+i*balancedD) = if i=11 then 3 else if i=72 then 1 else 0 := by
  have hnd : ¬61 ∣ balancedD := by norm_num [balancedD, Nat.dvd_iff_mod_eq_zero]
  have h := Erdos672AnchorCut.short_prime_row (n:=balancedN) (d:=balancedD) (k:=110)
    (p:=61) (j:=11) (e:=3) (by norm_num [balancedN]) (by norm_num [balancedD])
    (by norm_num) (by norm_num) hnd (by norm_num) balanced_61_val (by norm_num) i hi
  have hdist : Nat.dist i 11 = 61 ↔ i = 72 := by unfold Nat.dist; omega
  simpa [hdist] using h

theorem balanced_product_59 :
    padicValNat 59 (∏ i ∈ Finset.range 110, (balancedN+i*balancedD)) = 4 := by
  rw [Erdos672AnchorCut.ap_product_valuation (by norm_num [balancedN]) (by norm_num : Nat.Prime 59)]
  have hnd : ¬59 ∣ balancedD := by norm_num [balancedD, Nat.dvd_iff_mod_eq_zero]
  exact Erdos672AnchorCut.valuation_sum_double (by norm_num [balancedN]) (by norm_num [balancedD])
    (by norm_num) (by norm_num) hnd (by norm_num) (by norm_num) balanced_59_val (by norm_num)

theorem balanced_product_61 :
    padicValNat 61 (∏ i ∈ Finset.range 110, (balancedN+i*balancedD)) = 4 := by
  rw [Erdos672AnchorCut.ap_product_valuation (by norm_num [balancedN]) (by norm_num : Nat.Prime 61)]
  have hnd : ¬61 ∣ balancedD := by norm_num [balancedD, Nat.dvd_iff_mod_eq_zero]
  exact Erdos672AnchorCut.valuation_sum_double (by norm_num [balancedN]) (by norm_num [balancedD])
    (by norm_num) (by norm_num) hnd (by norm_num) (by norm_num) balanced_61_val (by norm_num)

/-- Every small prime has its square dividing an individual term. -/
theorem balanced_small_prime_square_support (p : ℕ) (hp : p.Prime) (hpk : p < 110) :
    ∃ i < 110, p^2 ∣ balancedN+i*balancedD := by
  by_cases h59 : p=59
  · subst p
    exact ⟨10, by norm_num, by norm_num [balancedN, balancedD, Nat.dvd_iff_mod_eq_zero]⟩
  by_cases h61 : p=61
  · subst p
    exact ⟨11, by norm_num, by norm_num [balancedN, balancedD, Nat.dvd_iff_mod_eq_zero]⟩
  interval_cases p
  all_goals try { norm_num at hp }
  all_goals try { norm_num at h59 }
  all_goals try { norm_num at h61 }
  all_goals exact ⟨0, by norm_num,
    by norm_num [balancedN, balancedD, Nat.dvd_iff_mod_eq_zero]⟩

theorem balanced_small_prime_squared (p : ℕ) (hp : p.Prime) (hpk : p < 110) :
    p^2 ∣ ∏ i ∈ Finset.range 110, (balancedN+i*balancedD) := by
  obtain ⟨i, hi, hdiv⟩ := balanced_small_prime_square_support p hp hpk
  exact hdiv.trans (Finset.dvd_prod_of_mem (fun i => balancedN+i*balancedD)
    (Finset.mem_range.mpr hi))

/-- All 29 primes below 110 have even total product valuation.  The full
product itself is deliberately not expanded. -/
theorem balanced_every_small_prime (p : ℕ) (hp : p.Prime) (hpk : p < 110) :
    2 ∣ padicValNat p (∏ i ∈ Finset.range 110, (balancedN+i*balancedD)) := by
  by_cases h59 : p = 59
  · subst p
    rw [balanced_product_59]
    norm_num
  by_cases h61 : p = 61
  · subst p
    rw [balanced_product_61]
    norm_num
  have hexp := balanced_center_zero_val p hp hpk h59 h61
  obtain ⟨hpow, hparity⟩ := center_exp_gap_and_parity p hp hpk
  have hsum := center_zero_sum (n:=balancedN) (d:=balancedD) (k:=110)
    (p:=p) (e:=centerExp p) (by norm_num [balancedN]) (by norm_num [balancedD])
    (by norm_num) hp (balanced_no_small_prime_in_step p hp hpk) hexp hpow
  have hfact : padicValNat p (110-1).factorial = factorial109Exp p := by
    simpa only [show 110-1=109 by norm_num] using factorial109_val p hp hpk
  rw [Erdos672AnchorCut.ap_product_valuation (by norm_num [balancedN]) hp, hsum, hfact]
  exact hparity

/-- The two nonzero squareclass rows cannot share any distance-row anchor,
even after allowing all possible labels of a row. -/
theorem balanced_no_common_anchor (j : ℕ) (hj : j < 110) :
    ¬ ((∀ i < 110, Erdos672PrimeRows.valuationRow 59 balancedN balancedD 2 i =
        Erdos672PrimeRows.distanceRow 59 110 2 j i) ∧
       (∀ i < 110, Erdos672PrimeRows.valuationRow 61 balancedN balancedD 2 i =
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
      if_neg hne, balanced_59_val, hv] at h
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
      if_neg hne, balanced_61_val, hv] at h
    have hdiv : (2 : ℕ) ∣ 3 := (ZMod.natCast_eq_zero_iff 3 2).mp h
    norm_num at hdiv
  omega

theorem balanced_product_113 :
    padicValNat 113 (∏ i ∈ Finset.range 110, (balancedN+i*balancedD)) = 1 := by
  rw [Erdos672AnchorCut.ap_product_valuation (by norm_num [balancedN]) (by norm_num : Nat.Prime 113)]
  have hnd : ¬113 ∣ balancedD := by norm_num [balancedD, Nat.dvd_iff_mod_eq_zero]
  exact large_prime_sum (by norm_num [balancedN]) (by norm_num [balancedD])
    (by norm_num) hnd (by norm_num) (by norm_num) (by norm_num) balanced_113_val

theorem balanced_example_not_power (l z : ℕ) (hl : 1 < l) :
    (∏ i ∈ Finset.range 110, (balancedN+i*balancedD)) ≠ z^l := by
  intro hprod
  have hsum := Erdos672AnchorCut.power_forces_sum_dvd
    (n:=balancedN) (by norm_num [balancedN]) (by norm_num : Nat.Prime 113) hprod
  have hv : (∑ i ∈ Finset.range 110, padicValNat 113 (balancedN+i*balancedD)) = 1 := by
    rw [← Erdos672AnchorCut.ap_product_valuation (by norm_num [balancedN]) (by norm_num : Nat.Prime 113)]
    exact balanced_product_113
  rw [hv] at hsum
  have : l ≤ 1 := Nat.le_of_dvd (by decide) hsum
  omega

#print axioms center_zero_sum
#print axioms large_prime_sum
#print axioms balanced_coprime
#print axioms balanced_small_prime_squared
#print axioms balanced_every_small_prime
#print axioms balanced_row_59
#print axioms balanced_row_61
#print axioms balanced_no_common_anchor
#print axioms balanced_product_59
#print axioms balanced_product_61
#print axioms balanced_product_113
#print axioms balanced_example_not_power

end Erdos672BalancedMixed
