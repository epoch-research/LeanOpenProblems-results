import Submission.Elementary371

/-!
# Large-prime label reversal obstruction for Erdős 371

For actual adjacent largest-prime-factor pairs, if their prime-label product
exceeds the available interval length, their reversed prime-label pair cannot
occur in that interval. This is an exact arithmetic obstruction to a
label-preserving pairing proof; it does not disprove scalar density one half,
because rises and falls with different labels may cancel.

This module does not import the specification.
-/

namespace Erdos371LabelObstruction

/-- A reversed largest-prime-factor pair forces the product of the two labels
to divide `n + m + 1`. -/
theorem reversed_labels_product_dvd {n m : ℕ} (hn : 2 ≤ n)
    (hp : Nat.maxPrimeFac n = Nat.maxPrimeFac (m + 1))
    (hq : Nat.maxPrimeFac (n + 1) = Nat.maxPrimeFac m) :
    Nat.maxPrimeFac n * Nat.maxPrimeFac (n + 1) ∣ n + m + 1 := by
  have hprimep := Nat.prime_maxPrimeFac_of_one_lt n (by omega)
  have hprimeq := Nat.prime_maxPrimeFac_of_one_lt (n + 1) (by omega)
  have hne : Nat.maxPrimeFac n ≠ Nat.maxPrimeFac (n + 1) :=
    Ne.symm (Erdos371Aux.maxPrimeFac_succ_ne n)
  have hcop : (Nat.maxPrimeFac n).Coprime (Nat.maxPrimeFac (n + 1)) :=
    (Nat.coprime_primes hprimep hprimeq).mpr hne
  have hpdn : Nat.maxPrimeFac n ∣ n := Nat.maxPrimeFac_dvd
  have hpdm : Nat.maxPrimeFac n ∣ m + 1 := by
    rw [hp]
    exact Nat.maxPrimeFac_dvd
  have hqdn : Nat.maxPrimeFac (n + 1) ∣ n + 1 := Nat.maxPrimeFac_dvd
  have hqdm : Nat.maxPrimeFac (n + 1) ∣ m := by
    rw [hq]
    exact Nat.maxPrimeFac_dvd
  have hpall : Nat.maxPrimeFac n ∣ n + m + 1 := by
    simpa [Nat.add_assoc] using Nat.dvd_add hpdn hpdm
  have hqall : Nat.maxPrimeFac (n + 1) ∣ n + m + 1 := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Nat.dvd_add hqdn hqdm
  exact hcop.mul_dvd_of_dvd_of_dvd hpall hqall

/-- If the product of two actual adjacent prime labels exceeds the entire
possible sum, the reversed label pair cannot occur below the same cutoff. -/
theorem no_reversed_labels_of_large_product {n m N : ℕ}
    (hn : 2 ≤ n) (hnN : n ≤ N) (hmN : m ≤ N)
    (hproduct : 2 * N + 1 < Nat.maxPrimeFac n * Nat.maxPrimeFac (n + 1)) :
    ¬ (Nat.maxPrimeFac n = Nat.maxPrimeFac (m + 1) ∧
      Nat.maxPrimeFac (n + 1) = Nat.maxPrimeFac m) := by
  rintro ⟨hp, hq⟩
  have hd := reversed_labels_product_dvd hn hp hq
  have hle := Nat.le_of_dvd (show 0 < n + m + 1 by omega) hd
  omega

/-- If the product of the labels exceeds the cutoff, the same ordered pair
of labels can occur at most once in that cutoff. -/
theorem unique_labels_of_large_product {n m N : ℕ}
    (hn : 2 ≤ n) (hnN : n ≤ N) (hmN : m ≤ N)
    (hproduct : N < Nat.maxPrimeFac n * Nat.maxPrimeFac (n + 1))
    (hp : Nat.maxPrimeFac n = Nat.maxPrimeFac m)
    (hq : Nat.maxPrimeFac (n + 1) = Nat.maxPrimeFac (m + 1)) : n = m := by
  have hprimep := Nat.prime_maxPrimeFac_of_one_lt n (by omega)
  have hprimeq := Nat.prime_maxPrimeFac_of_one_lt (n + 1) (by omega)
  have hne : Nat.maxPrimeFac n ≠ Nat.maxPrimeFac (n + 1) :=
    Ne.symm (Erdos371Aux.maxPrimeFac_succ_ne n)
  have hcop : (Nat.maxPrimeFac n).Coprime (Nat.maxPrimeFac (n + 1)) :=
    (Nat.coprime_primes hprimep hprimeq).mpr hne
  have hpn : Nat.maxPrimeFac n ∣ n := Nat.maxPrimeFac_dvd
  have hpm : Nat.maxPrimeFac n ∣ m := by rw [hp]; exact Nat.maxPrimeFac_dvd
  have hqn : Nat.maxPrimeFac (n + 1) ∣ n + 1 := Nat.maxPrimeFac_dvd
  have hqm : Nat.maxPrimeFac (n + 1) ∣ m + 1 := by rw [hq]; exact Nat.maxPrimeFac_dvd
  by_contra hnm
  by_cases hlt : n < m
  · have hpd : Nat.maxPrimeFac n ∣ m - n := Nat.dvd_sub hpm hpn
    have hqd : Nat.maxPrimeFac (n + 1) ∣ m - n := by
      simpa using Nat.dvd_sub hqm hqn
    have hd := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
    have hle := Nat.le_of_dvd (show 0 < m - n by omega) hd
    omega
  · have hpd : Nat.maxPrimeFac n ∣ n - m := Nat.dvd_sub hpn hpm
    have hqd : Nat.maxPrimeFac (n + 1) ∣ n - m := by
      simpa using Nat.dvd_sub hqn hqm
    have hd := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
    have hle := Nat.le_of_dvd (show 0 < n - m by omega) hd
    omega

/-- In particular, no adjacent prime-factor pair with both labels above
`sqrt (2N+1)` has a reversed copy anywhere below `N`. -/
theorem no_reversed_labels_above_sqrt {n m N : ℕ}
    (hn : 2 ≤ n) (hnN : n ≤ N) (hmN : m ≤ N)
    (hp : (2 * N + 1).sqrt < Nat.maxPrimeFac n)
    (hq : (2 * N + 1).sqrt < Nat.maxPrimeFac (n + 1)) :
    ¬ (Nat.maxPrimeFac n = Nat.maxPrimeFac (m + 1) ∧
      Nat.maxPrimeFac (n + 1) = Nat.maxPrimeFac m) := by
  have hp' : (2 * N + 1).sqrt + 1 ≤ Nat.maxPrimeFac n := by omega
  have hq' : (2 * N + 1).sqrt + 1 ≤ Nat.maxPrimeFac (n + 1) := by omega
  have hmul := Nat.mul_le_mul hp' hq'
  have hsq : 2 * N + 1 < ((2 * N + 1).sqrt + 1) * ((2 * N + 1).sqrt + 1) := by
    simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (2 * N + 1)
  exact no_reversed_labels_of_large_product hn hnN hmN (lt_of_lt_of_le hsq hmul)

/-- Indices below `N` whose left endpoint has a prime factor above `Y`. -/
def highLeft (Y N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun n => Y < Nat.maxPrimeFac n

/-- Indices below `N` whose right endpoint has a prime factor above `Y`. -/
def highRight (Y N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun n => Y < Nat.maxPrimeFac (n + 1)

/-- Actual adjacent pairs below `N` with both prime factors above `Y`. -/
def highPairs (Y N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun n => Y < Nat.maxPrimeFac n ∧ Y < Nat.maxPrimeFac (n + 1)

/-- Every pair in the supercritical set `highPairs` has no reversed-label
copy among indices below the same cutoff. -/
theorem highPairs_no_reversed_labels {N n m : ℕ}
    (hn : n ∈ highPairs (2 * N + 1).sqrt N) (hm : m < N) :
    ¬ (Nat.maxPrimeFac n = Nat.maxPrimeFac (m + 1) ∧
      Nat.maxPrimeFac (n + 1) = Nat.maxPrimeFac m) := by
  simp only [highPairs, Finset.mem_filter, Finset.mem_range] at hn
  have hY : 1 ≤ (2 * N + 1).sqrt := Nat.le_sqrt.mpr (by omega)
  have hp : 1 < Nat.maxPrimeFac n := lt_of_le_of_lt hY hn.2.1
  have hn1 : 1 < n := (Nat.one_lt_maxPrimeFac_iff n).mp hp
  exact no_reversed_labels_above_sqrt (by omega) (by omega) (by omega) hn.2.1 hn.2.2

/-- Shifting by one changes the high-factor count only at the endpoints; the
zero endpoint never contributes. -/
lemma highLeft_card_le_highRight (Y N : ℕ) : (highLeft Y N).card ≤ (highRight Y N).card := by
  let f : ℕ → ℕ := fun n => if Y < Nat.maxPrimeFac n then 1 else 0
  have hshift : (∑ n ∈ Finset.range N, f (n + 1)) + f 0 =
      (∑ n ∈ Finset.range N, f n) + f N :=
    (Finset.sum_range_succ' f N).symm.trans (Finset.sum_range_succ f N)
  have hzero : f 0 = 0 := by simp [f]
  have hl : (highLeft Y N).card = ∑ n ∈ Finset.range N, f n := by
    simp only [highLeft, Finset.card_filter, f]
  have hr : (highRight Y N).card = ∑ n ∈ Finset.range N, f (n + 1) := by
    simp only [highRight, Finset.card_filter, f]
  rw [hl, hr]
  omega

/-- Exact finite overlap bound. In particular, whenever more than half of
`n < N` have `P(n) > Y`, a positive number of adjacent pairs have both
largest factors above `Y`. -/
theorem highPairs_card_lower (Y N : ℕ) :
    2 * (highLeft Y N).card ≤ N + (highPairs Y N).card := by
  have hshift := highLeft_card_le_highRight Y N
  have hinter : highLeft Y N ∩ highRight Y N = highPairs Y N := by
    ext n
    simp only [highLeft, highRight, highPairs, Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
    tauto
  have hunion : (highLeft Y N ∪ highRight Y N).card ≤ N := by
    calc
      _ ≤ (Finset.range N).card := Finset.card_le_card (Finset.union_subset
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      _ = N := Finset.card_range N
  have hcard := Finset.card_union_add_card_inter (highLeft Y N) (highRight Y N)
  rw [hinter] at hcard
  omega

end Erdos371LabelObstruction

#print axioms Erdos371LabelObstruction.reversed_labels_product_dvd
#print axioms Erdos371LabelObstruction.no_reversed_labels_of_large_product
#print axioms Erdos371LabelObstruction.no_reversed_labels_above_sqrt

#print axioms Erdos371LabelObstruction.highPairs_card_lower

#print axioms Erdos371LabelObstruction.unique_labels_of_large_product

#print axioms Erdos371LabelObstruction.highPairs_no_reversed_labels
