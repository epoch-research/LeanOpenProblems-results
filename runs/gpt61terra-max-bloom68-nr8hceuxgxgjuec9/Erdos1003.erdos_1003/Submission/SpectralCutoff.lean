import Submission.SpectralFinite

/-!
# Effective finite truncations

We truncate a positive integer's prime support at the `j`-th Fermat number.
The resulting squarefree integer is bounded by an explicit computable
primorial and has the same parity.  Its normalized totient approximates the
original uniformly when the non-Fermat support is bounded.
-/

namespace Erdos1003.Spectral

open scoped Nat
open Finset

/-- Prime divisors no larger than the chosen Fermat cutoff. -/
def cutoffPrimeSupport (n j : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p ≤ Nat.fermatNumber j)

/-- The squarefree product of the selected prime divisors. -/
def cutoffRadical (n j : ℕ) : ℕ := ∏ p ∈ cutoffPrimeSupport n j, p

/-- A computable common bound on every truncated radical at this cutoff. -/
def cutoffSearchBound (j : ℕ) : ℕ :=
  2 * ∏ p ∈ (Finset.range (Nat.fermatNumber j + 1)).filter Nat.Prime, p

theorem cutoffPrimeSupport_prime {n j p : ℕ} (hp : p ∈ cutoffPrimeSupport n j) :
    Nat.Prime p := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1

theorem cutoffRadical_pos (n j : ℕ) : 0 < cutoffRadical n j := by
  unfold cutoffRadical
  exact Finset.prod_pos (fun p hp => (cutoffPrimeSupport_prime hp).pos)

theorem cutoffRadical_primeFactors (n j : ℕ) :
    (cutoffRadical n j).primeFactors = cutoffPrimeSupport n j := by
  unfold cutoffRadical
  exact Nat.primeFactors_prod (fun p hp => cutoffPrimeSupport_prime hp)

theorem cutoffSearchBound_pos (j : ℕ) : 0 < cutoffSearchBound j := by
  unfold cutoffSearchBound
  apply Nat.mul_pos (by omega)
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

theorem two_le_cutoffSearchBound (j : ℕ) : 2 ≤ cutoffSearchBound j := by
  unfold cutoffSearchBound
  have hp : 0 < ∏ p ∈ (Finset.range (Nat.fermatNumber j + 1)).filter Nat.Prime, p := by
    apply Finset.prod_pos
    intro p hp
    exact (Finset.mem_filter.mp hp).2.pos
  omega

theorem cutoffRadical_le_searchBound (n j : ℕ) : cutoffRadical n j ≤ cutoffSearchBound j := by
  let U := (Finset.range (Nat.fermatNumber j + 1)).filter Nat.Prime
  have hUpos : 0 < ∏ p ∈ U, p := by
    apply Finset.prod_pos
    intro p hp
    exact (Finset.mem_filter.mp hp).2.pos
  have hsubset : cutoffPrimeSupport n j ⊆ U := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega), (Nat.mem_primeFactors.mp hp'.1).1⟩
  have hdiv : cutoffRadical n j ∣ ∏ p ∈ U, p := by
    unfold cutoffRadical
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsubset
  have hle := Nat.le_of_dvd hUpos hdiv
  change cutoffRadical n j ≤ 2 * ∏ p ∈ U, p
  omega

/-- Cutting the support cannot introduce a non-Fermat prime. -/
theorem cutoffRadical_nonFermatSupport (n j : ℕ) :
    nonFermatSupport (cutoffRadical n j) =
      (nonFermatSupport n).filter (fun p => p ≤ Nat.fermatNumber j) := by
  ext p
  simp [nonFermatSupport, cutoffRadical_primeFactors, cutoffPrimeSupport,
    and_assoc, and_left_comm, and_comm]

theorem cutoffRadical_nonFermat_card_le (n j : ℕ) :
    (nonFermatSupport (cutoffRadical n j)).card ≤ (nonFermatSupport n).card := by
  rw [cutoffRadical_nonFermatSupport]
  exact Finset.card_filter_le _ _

/-- The prime two is always below the cutoff, so parity is preserved. -/
theorem cutoffRadical_two_dvd_iff {n j : ℕ} (hn : 0 < n) :
    2 ∣ cutoffRadical n j ↔ 2 ∣ n := by
  have htwo : 2 ≤ Nat.fermatNumber j := (Nat.two_lt_fermatNumber j).le
  have hc := cutoffRadical_pos n j
  have hmemcut : 2 ∈ (cutoffRadical n j).primeFactors ↔ 2 ∣ cutoffRadical n j := by
    simp [Nat.mem_primeFactors, Nat.prime_two, hc.ne']
  have hmemn : 2 ∈ n.primeFactors ↔ 2 ∣ n := by
    simp [Nat.mem_primeFactors, Nat.prime_two, hn.ne']
  rw [← hmemcut, cutoffRadical_primeFactors, cutoffPrimeSupport, Finset.mem_filter, hmemn]
  simp [htwo]

theorem cutoffRadical_even_iff {n j : ℕ} (hn : 0 < n) :
    Even (cutoffRadical n j) ↔ Even n := by
  simp only [even_iff_two_dvd, cutoffRadical_two_dvd_iff hn]

theorem cutoffRadical_odd_iff {n j : ℕ} (hn : 0 < n) :
    Odd (cutoffRadical n j) ↔ Odd n := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, cutoffRadical_even_iff hn]

/-- Every Fermat factor before the selected index is retained. -/
theorem cutoffRadical_fermatSelector_prefix (n j : ℕ) {i : ℕ} (hi : i < j) :
    fermatSelector (cutoffRadical n j) i = fermatSelector n i := by
  have hle : Nat.fermatNumber i ≤ Nat.fermatNumber j :=
    Nat.fermatNumber_strictMono.monotone hi.le
  simp [fermatSelector, cutoffRadical_primeFactors, cutoffPrimeSupport, hle]

/-- A useful Lipschitz estimate for products of numbers in `[0,1]`. -/
theorem unit_interval_product_lipschitz {a b c d r s : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hab : |a-b| ≤ r) (hcd : |c-d| ≤ s) :
    |a*c-b*d| ≤ r+s := by
  have ht : |a*c-b*d| ≤ |a*(c-d)| + |(a-b)*d| := by
    calc
      |a*c-b*d| = |a*(c-d)+(a-b)*d| := by congr 1 <;> ring
      _ ≤ |a*(c-d)| + |(a-b)*d| := abs_add_le _ _
  rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hd0] at ht
  have hc := mul_le_of_le_one_left (abs_nonneg (c-d)) ha1
  have hb := mul_le_of_le_one_right (abs_nonneg (a-b)) hd1
  linarith


/-- The finite truncation approximates the original normalized totient with a
uniform, explicit error.  Both the non-Fermat tail and the complete Fermat tail
are controlled, without any assumption on the number of Fermat primes. -/
theorem cutoffRadical_normalized_error {n K : ℕ} (hn : 0 < n)
    (hcard : (nonFermatSupport n).card ≤ K) (j : ℕ) :
    |(normalizedTotient (cutoffRadical n j) : ℝ) - (normalizedTotient n : ℝ)| ≤
      ((K : ℝ) + 1) / (fermatPower j : ℝ) := by
  let S := nonFermatSupport n
  let A := S.filter (fun p => p ≤ Nat.fermatNumber j)
  let R := S.filter (fun p => Nat.fermatNumber j < p)
  have hSprime : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    exact (nonFermatSupport_odd_prime hp).1
  have hAprime : ∀ p ∈ A, Nat.Prime p := by
    intro p hp
    exact hSprime p (Finset.mem_filter.mp hp).1
  have hRprime : ∀ p ∈ R, Nat.Prime p := by
    intro p hp
    exact hSprime p (Finset.mem_filter.mp hp).1
  have hRcard : R.card ≤ K := (Finset.card_filter_le _ _).trans hcard
  have hRlarge : ∀ p ∈ R, Nat.fermatNumber j < p := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hfactor : primeEulerProd S = primeEulerProd A * primeEulerProd R := by
    have h := Finset.prod_filter_mul_prod_filter_not S
      (fun p => p ≤ Nat.fermatNumber j) primeEulerFactor
    change primeEulerProd A * primeEulerProd (S.filter (fun p => ¬ p ≤ Nat.fermatNumber j)) =
      primeEulerProd S at h
    have hfilter : S.filter (fun p => ¬ p ≤ Nat.fermatNumber j) = R := by
      ext p
      simp [R, not_le]
    rw [hfilter] at h
    exact h.symm
  have htpos : (0:ℝ) < fermatPower j := by
    exact_mod_cast fermatPower_pos_nat j
  have hden : (fermatPower j : ℝ) ≤ ((Nat.fermatNumber j + 1 : ℕ) : ℝ) := by
    rw [fermatNumber_eq_power_add_one]
    push_cast
    linarith
  have hrecip := one_div_le_one_div_of_le htpos hden
  have hdef := primeEulerProd_large_defect (S := R) hRprime hRcard hRlarge
  have hdef' : 1 - primeEulerProd R ≤ (K:ℝ) / (fermatPower j : ℝ) := by
    apply hdef.trans
    calc
      (K:ℝ) / ((Nat.fermatNumber j+1 : ℕ) : ℝ) =
          (K:ℝ) * (1 / ((Nat.fermatNumber j+1 : ℕ) : ℝ)) := by ring
      _ ≤ (K:ℝ) * (1 / (fermatPower j : ℝ)) :=
        mul_le_mul_of_nonneg_left hrecip (Nat.cast_nonneg K)
      _ = (K:ℝ) / (fermatPower j : ℝ) := by ring
  have hA0 : 0 ≤ primeEulerProd A := (primeEulerProd_pos hAprime).le
  have hA1 : primeEulerProd A ≤ 1 := primeEulerProd_le_one hAprime
  have hR1 : primeEulerProd R ≤ 1 := primeEulerProd_le_one hRprime
  have hNFdiff : |primeEulerProd A - primeEulerProd S| ≤
      (K:ℝ) / (fermatPower j : ℝ) := by
    rw [hfactor]
    have hnonneg := mul_nonneg hA0 (sub_nonneg.mpr hR1)
    have h0 : 0 ≤ primeEulerProd A - primeEulerProd A * primeEulerProd R := by nlinarith
    rw [abs_of_nonneg h0]
    have hmult := mul_nonneg (sub_nonneg.mpr hA1) (sub_nonneg.mpr hR1)
    nlinarith
  have hprefix : fermatPartial (fermatSelector (cutoffRadical n j)) j =
      fermatPartial (fermatSelector n) j :=
    fermatPartial_congr (fun i hi => cutoffRadical_fermatSelector_prefix n j hi)
  have htail1 := fermatLimit_tail_bound (fermatSelector (cutoffRadical n j)) j
  have htail2 := fermatLimit_tail_bound (fermatSelector n) j
  rw [hprefix] at htail1
  have hFdiff : |fermatLimit (fermatSelector (cutoffRadical n j)) -
      fermatLimit (fermatSelector n)| ≤ 1 / (fermatPower j : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [htail1.1, htail1.2, htail2.1, htail2.2]
  have hproduct := unit_interval_product_lipschitz hA0 hA1
    (fermatLimit_pos (fermatSelector n)).le (fermatLimit_le_one (fermatSelector n)) hNFdiff hFdiff
  let P : ℝ := if 2 ∣ n then (1/2 : ℝ) else 1
  have hP0 : 0 ≤ P := by dsimp [P]; split_ifs <;> norm_num
  have hP1 : P ≤ 1 := by dsimp [P]; split_ifs <;> norm_num
  have hscaled : |P * (primeEulerProd A * fermatLimit (fermatSelector (cutoffRadical n j)) -
      primeEulerProd S * fermatLimit (fermatSelector n))| ≤
      (K:ℝ) / (fermatPower j : ℝ) + 1 / (fermatPower j : ℝ) := by
    rw [abs_mul, abs_of_nonneg hP0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hP1).trans hproduct
  have hnorm := normalizedTotient_spectral_factorization hn
  have hcut := normalizedTotient_spectral_factorization (cutoffRadical_pos n j)
  simp only [cutoffRadical_two_dvd_iff hn, cutoffRadical_nonFermatSupport] at hcut
  calc
    |(normalizedTotient (cutoffRadical n j) : ℝ) - (normalizedTotient n : ℝ)| =
        |P * (primeEulerProd A * fermatLimit (fermatSelector (cutoffRadical n j)) -
          primeEulerProd S * fermatLimit (fermatSelector n))| := by
      rw [hcut, hnorm]
      dsimp [P, A, S]
      congr 1 <;> ring
    _ ≤ (K:ℝ) / (fermatPower j : ℝ) + 1 / (fermatPower j : ℝ) := hscaled
    _ = ((K:ℝ)+1) / (fermatPower j : ℝ) := by ring

end Erdos1003.Spectral
