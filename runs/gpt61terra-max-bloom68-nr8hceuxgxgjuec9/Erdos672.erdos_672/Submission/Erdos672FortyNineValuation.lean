import Submission.Erdos672AnchorCut
import Mathlib.Tactic

/-!
A 47-adic necessary condition for a 49-term, 49th-power product.
This file is an unconditional valuation lemma and a *conditional* small-step
cut: the latter explicitly assumes a numerical height bound.  It does not
prove the unrestricted target and does not import the specification.
-/

open scoped BigOperators
namespace Erdos672FortyNineValuation
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

/-- For each center in `{0,...,48}` there is at most one index at distance 47. -/
theorem index_distance_count (j : ℕ) (hj : j < 49) :
    (∑ i ∈ Finset.range 49, if Nat.dist i j = 47 then 1 else 0 : ℕ) ≤ 1 := by
  let target := if j < 47 then j+47 else j-47
  have htarget (i : ℕ) (hi : i < 49) (h : Nat.dist i j = 47) : i = target := by
    dsimp [target]
    unfold Nat.dist at h
    split_ifs <;> omega
  calc
    _ ≤ ∑ i ∈ Finset.range 49, (if i = target then 1 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs with hdist heq
      · omega
      · exact False.elim (heq (htarget i (Finset.mem_range.mp hi) hdist))
      · omega
      · omega
    _ ≤ 1 := by simp only [Finset.sum_ite_eq', Finset.mem_range]; split_ifs <;> omega

/-- If 47 is prime to the step and the product is a 49th power, one
term is divisible by `47^48`. -/
theorem high_prime_term {n d q : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hd47 : ¬ 47 ∣ d)
    (hprod : (∏ i ∈ Finset.range 49, (n+i*d)) = q^49) :
    ∃ j < 49, 47^48 ∣ n+j*d := by
  have hp : Nat.Prime 47 := by norm_num
  let : Fact (Nat.Prime 47) := ⟨hp⟩
  have hc : d.Coprime 47 := (hp.coprime_iff_not_dvd.mpr hd47).symm
  obtain ⟨i, hi, hdiv⟩ := Erdos672PrimeRows.exists_term_divisible_of_coprime_step
    (n:=n) (m:=47) (by norm_num) hc
  have hvi : 1 ≤ padicValNat 47 (n+i*d) :=
    one_le_padicValNat_of_dvd (by omega : n+i*d ≠ 0) hdiv
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range 49)
    (fun t => padicValNat 47 (n+t*d)) (Finset.nonempty_range_iff.mpr (by norm_num))
  have hj' : j < 49 := Finset.mem_range.mp hj
  have hmax' : ∀ t < 49, padicValNat 47 (n+t*d) ≤ padicValNat 47 (n+j*d) := by
    intro t ht
    exact hmax t (Finset.mem_range.mpr ht)
  have hepos : 0 < padicValNat 47 (n+j*d) := by
    have hh := hmax' i (by omega)
    omega
  have hrest : (∑ t ∈ (Finset.range 49).erase j, padicValNat 47 (n+t*d)) ≤ 1 := by
    calc
      _ = ∑ t ∈ (Finset.range 49).erase j, (if Nat.dist t j = 47 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro t ht
        have ht' := Finset.mem_erase.mp ht
        have htk : t < 49 := Finset.mem_range.mp ht'.2
        rw [Erdos672PrimeRows.valuation_eq_distance_of_max hn hp hd47 hj' hmax' htk ht'.1]
        apply Erdos672AnchorCut.short_distance_valuation hp
        · exact Nat.dist_pos_of_ne ht'.1
        · unfold Nat.dist; omega
      _ ≤ ∑ t ∈ Finset.range 49, (if Nat.dist t j = 47 then 1 else 0) :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset j (Finset.range 49))
      _ ≤ 1 := index_distance_count j hj'
  have hsum := Erdos672AnchorCut.power_forces_sum_dvd hn hp hprod
  have heq := Finset.add_sum_erase (Finset.range 49)
    (fun t => padicValNat 47 (n+t*d)) hj
  have hsumpos : 0 < ∑ t ∈ Finset.range 49, padicValNat 47 (n+t*d) := by omega
  have hlarge := Nat.le_of_dvd hsumpos hsum
  have he48 : 48 ≤ padicValNat 47 (n+j*d) := by omega
  refine ⟨j, hj', ?_⟩
  exact (padicValNat_dvd_iff_le (by omega : n+j*d ≠ 0)).mpr he48

/-- Exact numerical comparison underlying the `29^26` cutoff. -/
theorem step_bound_arithmetic :
    200*(29^26)^2 + 48*29^26 < 47^48 := by norm_num

/-- Conditional cutoff: if the height bound `n ≤ 200*d²` is supplied, a
step `29^a` with `a ≤ 26` cannot yield a 49th-power product. -/
theorem small_29_power_step_under_height {n a q : ℕ}
    (hn : 0 < n) (ha : a ≤ 26) (hheight : n ≤ 200*(29^a)^2) :
    (∏ i ∈ Finset.range 49, (n+i*29^a)) ≠ q^49 := by
  intro hprod
  have hd : 0 < 29^a := by positivity
  have hp47 : Nat.Prime 47 := by norm_num
  have hp29 : ¬ 47 ∣ (29 : ℕ) := by norm_num
  have hd47 : ¬ 47 ∣ 29^a := fun h => hp29 (hp47.dvd_of_dvd_pow h)
  obtain ⟨j, hj, hdiv⟩ := high_prime_term hn hd hd47 hprod
  have hterm : 47^48 ≤ n+j*29^a :=
    Nat.le_of_dvd (lt_of_lt_of_le hn (Nat.le_add_right _ _)) hdiv
  have hjle : j ≤ 48 := Nat.le_of_lt_succ hj
  have hindex : j*29^a ≤ 48*29^a := Nat.mul_le_mul_right _ hjle
  have hdmax : 29^a ≤ 29^26 := Nat.pow_le_pow_right (by norm_num) ha
  have hsq : (29^a)^2 ≤ (29^26)^2 := Nat.pow_le_pow_left hdmax 2
  have hmul1 := Nat.mul_le_mul_left 200 hsq
  have hmul2 := Nat.mul_le_mul_left 48 hdmax
  have hlast : n+j*29^a ≤ 200*(29^a)^2+48*29^a := Nat.add_le_add hheight hindex
  have hlimit : 200*(29^a)^2+48*29^a ≤ 200*(29^26)^2+48*29^26 :=
    Nat.add_le_add hmul1 hmul2
  have hcontra : 47^48 < 47^48 :=
    (hterm.trans (hlast.trans hlimit)).trans_lt step_bound_arithmetic
  exact (lt_irrefl _) hcontra

#print axioms index_distance_count
#print axioms high_prime_term
#print axioms step_bound_arithmetic
#print axioms small_29_power_step_under_height
end Erdos672FortyNineValuation
