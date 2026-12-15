import Submission.Erdos672AnchorCut
import Mathlib.Tactic

/-!
# Upper-half prime anchors

For any positive AP and any prime `p` with `p ≤ k ≤ 2*p`, a perfect
`l`th-power product forces one of the terms to be divisible by `p^(l-1)`,
provided `p` does not divide the step.  For odd primes with `p ≤ k ≤ 3*p`,
the analogous anchor exponent is `l-2`.  The results use no statement from
`Submission.Spec` and do not prove or disprove the Erdős 672 existential.
-/

open scoped BigOperators
namespace Erdos672UpperHalfAnchor
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

/-- At most one index is at distance `p` from `j` when `k ≤ 2p`. -/
theorem index_distance_count {k p : ℕ} (hkp : k ≤ 2*p) (j : ℕ) (_hj : j < k) :
    (∑ i ∈ Finset.range k, if Nat.dist i j = p then 1 else 0 : ℕ) ≤ 1 := by
  let target := if j < p then j+p else j-p
  have htarget (i : ℕ) (hi : i < k) (h : Nat.dist i j = p) : i = target := by
    dsimp [target]
    unfold Nat.dist at h
    split_ifs <;> omega
  calc
    _ ≤ ∑ i ∈ Finset.range k, (if i = target then 1 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs with hdist heq
      · omega
      · exact False.elim (heq (htarget i (Finset.mem_range.mp hi) hdist))
      · omega
      · omega
    _ ≤ 1 := by simp only [Finset.sum_ite_eq', Finset.mem_range]; split_ifs <;> omega

/-- General upper-half prime anchor, valid for any exponent. -/
theorem high_anchor {n d k p l q : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpk : p ≤ k) (hkp : k ≤ 2*p) (hpd : ¬p ∣ d)
    (hprod : (∏ i ∈ Finset.range k, (n+i*d)) = q^l) :
    ∃ j < k, p^(l-1) ∣ n+j*d := by
  let : Fact p.Prime := ⟨hp⟩
  have hc : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hpd).symm
  obtain ⟨i, hi, hdiv⟩ := Erdos672PrimeRows.exists_term_divisible_of_coprime_step
    (n:=n) hp.pos hc
  have hvi : 1 ≤ padicValNat p (n+i*d) :=
    one_le_padicValNat_of_dvd (by omega : n+i*d ≠ 0) hdiv
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range k)
    (fun t => padicValNat p (n+t*d)) (Finset.nonempty_range_iff.mpr (by omega))
  have hj' : j < k := Finset.mem_range.mp hj
  have hmax' : ∀ t < k, padicValNat p (n+t*d) ≤ padicValNat p (n+j*d) := by
    intro t ht
    exact hmax t (Finset.mem_range.mpr ht)
  have hepos : 0 < padicValNat p (n+j*d) := by
    have hh := hmax' i (by omega)
    omega
  have hrest : (∑ t ∈ (Finset.range k).erase j, padicValNat p (n+t*d)) ≤ 1 := by
    calc
      _ = ∑ t ∈ (Finset.range k).erase j, (if Nat.dist t j = p then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro t ht
        have ht' := Finset.mem_erase.mp ht
        have htk : t < k := Finset.mem_range.mp ht'.2
        rw [Erdos672PrimeRows.valuation_eq_distance_of_max hn hp hpd hj' hmax' htk ht'.1]
        apply Erdos672AnchorCut.short_distance_valuation hp
        · exact Nat.dist_pos_of_ne ht'.1
        · unfold Nat.dist; omega
      _ ≤ ∑ t ∈ Finset.range k, (if Nat.dist t j = p then 1 else 0) :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset j (Finset.range k))
      _ ≤ 1 := index_distance_count hkp j hj'
  have hsum := Erdos672AnchorCut.power_forces_sum_dvd hn hp hprod
  have heq := Finset.add_sum_erase (Finset.range k)
    (fun t => padicValNat p (n+t*d)) hj
  have hsumpos : 0 < ∑ t ∈ Finset.range k, padicValNat p (n+t*d) := by omega
  have hlarge := Nat.le_of_dvd hsumpos hsum
  have he : l-1 ≤ padicValNat p (n+j*d) := by omega
  exact ⟨j, hj', (padicValNat_dvd_iff_le (by omega : n+j*d ≠ 0)).mpr he⟩

/-- The five anchors used in the exact `29^a` step obstruction. -/
theorem five_49_anchors {n a q : ℕ} (hn : 0 < n)
    (hprod : (∏ i ∈ Finset.range 49, (n+i*29^a)) = q^49) :
    (∃ j < 49, 31^48 ∣ n+j*29^a) ∧
    (∃ j < 49, 37^48 ∣ n+j*29^a) ∧
    (∃ j < 49, 41^48 ∣ n+j*29^a) ∧
    (∃ j < 49, 43^48 ∣ n+j*29^a) ∧
    (∃ j < 49, 47^48 ∣ n+j*29^a) := by
  have step_prime {p : ℕ} (hp : p.Prime) (h : ¬p ∣ 29) : ¬p ∣ 29^a :=
    fun hpow => h (hp.dvd_of_dvd_pow hpow)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact high_anchor hn (by norm_num) (by norm_num) (by norm_num)
      (step_prime (by norm_num) (by norm_num)) hprod
  · exact high_anchor hn (by norm_num) (by norm_num) (by norm_num)
      (step_prime (by norm_num) (by norm_num)) hprod
  · exact high_anchor hn (by norm_num) (by norm_num) (by norm_num)
      (step_prime (by norm_num) (by norm_num)) hprod
  · exact high_anchor hn (by norm_num) (by norm_num) (by norm_num)
      (step_prime (by norm_num) (by norm_num)) hprod
  · exact high_anchor hn (by norm_num) (by norm_num) (by norm_num)
      (step_prime (by norm_num) (by norm_num)) hprod

/-- A positive multiple of `p` below `3p` is `p` or `2p`. -/
theorem small_multiple_le_two {p x : ℕ} (_hp : 0 < p) (hx : 0 < x)
    (hbound : x < 3*p) (hdiv : p ∣ x) : x = p ∨ x = 2*p := by
  obtain ⟨b, hb⟩ := hdiv
  have hbpos : 0 < b := by
    by_contra hh
    have : b = 0 := by omega
    simp [this] at hb
    omega
  have hb3 : b < 3 := by
    by_contra hh
    have hh' : 3 ≤ b := by omega
    have hh'' := Nat.mul_le_mul_left p hh'
    rw [hb] at hbound
    omega
  have h : b = 1 ∨ b = 2 := by omega
  rcases h with h | h <;> subst b <;> simp_all [Nat.mul_comm]

/-- For an odd prime, the valuation below three times the prime is
one exactly at `p` and `2p`, and is otherwise zero. -/
theorem short_distance_valuation_three {p x : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hx : 0 < x) (hbound : x < 3*p) :
    padicValNat p x = if x = p ∨ x = 2*p then 1 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hxp : x = p
  · subst x
    simp
  · by_cases hx2 : x = 2*p
    · subst x
      rw [if_pos (Or.inr rfl), padicValNat.mul (by decide : (2:ℕ) ≠ 0) hp.ne_zero]
      have h2 : ¬ p ∣ 2 := by
        intro h
        have hh := Nat.le_of_dvd (by norm_num : 0 < 2) h
        omega
      rw [padicValNat.eq_zero_of_not_dvd h2, padicValNat.self hp.one_lt]
    · have hnd : ¬p ∣ x := by
        intro h
        rcases small_multiple_le_two hp.pos hx hbound h with h | h
        · exact hxp h
        · exact hx2 h
      simp [hxp, hx2, padicValNat.eq_zero_of_not_dvd hnd]

/-- At most two other indices can be separated from a given index by a
positive multiple of `p` when `k ≤ 3p`. -/
theorem index_distance_count_three {k p : ℕ} (hkp : k ≤ 3*p) (j : ℕ) (_hj : j < k) :
    (∑ i ∈ Finset.range k,
      if Nat.dist i j = p ∨ Nat.dist i j = 2*p then 1 else 0 : ℕ) ≤ 2 := by
  let t1 := if j < p then j+p else j-p
  let t2 := if j+2*p < k then j+2*p else if p ≤ j ∧ j+p < k then j+p else j-2*p
  have htarget (i : ℕ) (hi : i < k)
      (h : Nat.dist i j = p ∨ Nat.dist i j = 2*p) : i = t1 ∨ i = t2 := by
    dsimp [t1,t2]
    unfold Nat.dist at h
    split_ifs <;> omega
  have hb1 : (∑ i ∈ Finset.range k, (if i = t1 then 1 else 0 : ℕ)) ≤ 1 := by
    simp only [Finset.sum_ite_eq', Finset.mem_range]
    split_ifs <;> omega
  have hb2 : (∑ i ∈ Finset.range k, (if i = t2 then 1 else 0 : ℕ)) ≤ 1 := by
    simp only [Finset.sum_ite_eq', Finset.mem_range]
    split_ifs <;> omega
  calc
    _ ≤ ∑ i ∈ Finset.range k,
          ((if i=t1 then 1 else 0 : ℕ) + (if i=t2 then 1 else 0 : ℕ)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hit := htarget i (Finset.mem_range.mp hi)
      split_ifs with h h1 h2
      · omega
      · omega
      · omega
      · exact False.elim (by rcases hit h with h' | h' <;> contradiction)
      · omega
      · omega
      · omega
      · omega
    _ ≤ 2 := by rw [Finset.sum_add_distrib]; omega

/-- A prime with at most three hits forces an `l-2` valuation anchor. -/
theorem high_anchor_three {n d k p l q : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpk : p ≤ k) (hkp : k ≤ 3*p) (hpd : ¬p ∣ d)
    (hprod : (∏ i ∈ Finset.range k, (n+i*d)) = q^l) :
    ∃ j < k, p^(l-2) ∣ n+j*d := by
  let : Fact p.Prime := ⟨hp⟩
  have hc : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hpd).symm
  obtain ⟨i, hi, hdiv⟩ := Erdos672PrimeRows.exists_term_divisible_of_coprime_step
    (n:=n) hp.pos hc
  have hvi : 1 ≤ padicValNat p (n+i*d) :=
    one_le_padicValNat_of_dvd (by omega : n+i*d ≠ 0) hdiv
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range k)
    (fun t => padicValNat p (n+t*d)) (Finset.nonempty_range_iff.mpr (by omega))
  have hj' : j < k := Finset.mem_range.mp hj
  have hmax' : ∀ t < k, padicValNat p (n+t*d) ≤ padicValNat p (n+j*d) := by
    intro t ht
    exact hmax t (Finset.mem_range.mpr ht)
  have hepos : 0 < padicValNat p (n+j*d) := by
    have hh := hmax' i (by omega)
    omega
  have hrest : (∑ t ∈ (Finset.range k).erase j, padicValNat p (n+t*d)) ≤ 2 := by
    calc
      _ = ∑ t ∈ (Finset.range k).erase j,
          (if Nat.dist t j = p ∨ Nat.dist t j = 2*p then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro t ht
        have ht' := Finset.mem_erase.mp ht
        have htk : t < k := Finset.mem_range.mp ht'.2
        rw [Erdos672PrimeRows.valuation_eq_distance_of_max hn hp hpd hj' hmax' htk ht'.1]
        apply short_distance_valuation_three hp hp3
        · exact Nat.dist_pos_of_ne ht'.1
        · unfold Nat.dist; omega
      _ ≤ ∑ t ∈ Finset.range k,
          (if Nat.dist t j = p ∨ Nat.dist t j = 2*p then 1 else 0) :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset j (Finset.range k))
      _ ≤ 2 := index_distance_count_three hkp j hj'
  have hsum := Erdos672AnchorCut.power_forces_sum_dvd hn hp hprod
  have heq := Finset.add_sum_erase (Finset.range k)
    (fun t => padicValNat p (n+t*d)) hj
  have hsumpos : 0 < ∑ t ∈ Finset.range k, padicValNat p (n+t*d) := by omega
  have hlarge := Nat.le_of_dvd hsumpos hsum
  have he : l-2 ≤ padicValNat p (n+j*d) := by omega
  exact ⟨j, hj', (padicValNat_dvd_iff_le (by omega : n+j*d ≠ 0)).mpr he⟩

/-- Three additional anchors for the 49-term, 49th-power, `29^a` case. -/
theorem three_49_anchors {n a q : ℕ} (hn : 0 < n)
    (hprod : (∏ i ∈ Finset.range 49, (n+i*29^a)) = q^49) :
    (∃ j < 49, 17^47 ∣ n+j*29^a) ∧
    (∃ j < 49, 19^47 ∣ n+j*29^a) ∧
    (∃ j < 49, 23^47 ∣ n+j*29^a) := by
  have step_prime {p : ℕ} (hp : p.Prime) (h : ¬p ∣ 29) : ¬p ∣ 29^a :=
    fun hpow => h (hp.dvd_of_dvd_pow hpow)
  refine ⟨?_, ?_, ?_⟩
  · exact high_anchor_three hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (step_prime (by norm_num) (by norm_num)) hprod
  · exact high_anchor_three hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (step_prime (by norm_num) (by norm_num)) hprod
  · exact high_anchor_three hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (step_prime (by norm_num) (by norm_num)) hprod

/-- Upper bound used to choose the least positive seven-prime CRT residue. -/
theorem seven_anchor_modulus_bound :
    200*(29^171)^2 + 48*29^171 <
      43^48 * 31^48 * 37^48 * 41^48 * 47^48 * 23^47 * 19^47 := by
  norm_num

#print axioms seven_anchor_modulus_bound
#print axioms small_multiple_le_two
#print axioms short_distance_valuation_three
#print axioms index_distance_count_three
#print axioms high_anchor_three
#print axioms three_49_anchors

#print axioms index_distance_count
#print axioms high_anchor
#print axioms five_49_anchors
end Erdos672UpperHalfAnchor
