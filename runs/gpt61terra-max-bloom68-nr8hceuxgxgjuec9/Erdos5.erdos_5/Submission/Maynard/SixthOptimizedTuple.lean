import Submission.Maynard.SixthBoundedGaps
import Submission.GPY.SingularSubsets

/-!
# A compact explicit admissible 395-tuple

The tuple is a finite wheel slice.  For each relevant prime modulus the
certificate records a missing residue; its entire short arithmetic progression
is checked against the wheel by kernel reduction.  No `native_decide` is used.
-/

open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Maynard.SixthOptimizedTuple

open GPY.SelbergBridge GPY.SingularSubsets Maynard.GeneralBoundedGaps

/-- A 60-primorial wheel slice in `[149,2971]`. -/
def candidate : Finset ℕ :=
  (Finset.Icc 149 2971).filter (fun n => Nat.Coprime 1922760350154212639070 n)

/-- A missing residue for each prime modulus between 149 and 395. -/
def missing (p : ℕ) : ℕ := match p with
  | 149 => 22
  | 151 => 20
  | 157 => 85
  | 163 => 45
  | 167 => 82
  | 173 => 34
  | 179 => 47
  | 181 => 25
  | 191 => 11
  | 193 => 7
  | 197 => 1
  | 199 => 8
  | 211 => 29
  | 223 => 12
  | 227 => 1
  | 229 => 11
  | 233 => 4
  | 239 => 7
  | 241 => 2
  | 251 => 13
  | 257 => 8
  | 263 => 2
  | 269 => 34
  | 271 => 17
  | 277 => 2
  | 281 => 8
  | 283 => 15
  | 293 => 5
  | 307 => 2
  | 311 => 3
  | 313 => 3
  | 317 => 1
  | 331 => 5
  | 337 => 1
  | 347 => 3
  | 349 => 1
  | 353 => 1
  | 359 => 2
  | 367 => 4
  | 373 => 3
  | 379 => 1
  | 383 => 1
  | 389 => 1
  | _ => 0

theorem candidate_card : candidate.card = 395 := by decide

/-- The short progressions in the certificate contain no wheel-coprime
integer in the tuple's interval. -/
theorem missing_certificate :
    ∀ p ∈ Finset.Icc 149 395, p.Prime →
      missing p < p ∧ ∀ t ∈ Finset.Icc 0 20,
        149 ≤ missing p + t * p → missing p + t * p ≤ 2971 →
          ¬ Nat.Coprime 1922760350154212639070 (missing p + t * p) := by decide

/-- Every wheel-coprime entry is prime, since a composite below `2971`
has a prime factor at most `60`. -/
theorem candidate_prime {n : ℕ} (hn : n ∈ candidate) : n.Prime := by
  have hn' : n ∈ Finset.Icc 149 2971 ∧
      Nat.Coprime 1922760350154212639070 n := by
    simpa only [candidate, Finset.mem_filter] using hn
  have hI := Finset.mem_Icc.mp hn'.1
  have hcop : (primorial 60).Coprime n := by
    rw [Maynard.SixthBoundedGaps.primorial_60_eq]
    exact hn'.2
  by_contra hnot
  have hnpos : 0 < n := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hnpos hnot
  have hsmall : n.minFac ≤ 60 := by
    by_contra h
    have h61 : 61 ≤ n.minFac := by omega
    have hpow : (61 : ℕ) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left h61 2
    norm_num at hpow
    omega
  have hd : n.minFac ∣ primorial 60 := hp.dvd_primorial_iff.mpr hsmall
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd (Nat.minFac_dvd n)) hcop

theorem candidate_bounds {n : ℕ} (hn : n ∈ candidate) : 149 ≤ n ∧ n ≤ 2971 := by
  have hn' : n ∈ Finset.Icc 149 2971 ∧
      Nat.Coprime 1922760350154212639070 n := by
    simpa only [candidate, Finset.mem_filter] using hn
  exact Finset.mem_Icc.mp hn'.1

/-- Every prime modulus at most the tuple size has a missed residue. -/
theorem missing_for_small_prime {p : ℕ} (hp : p.Prime) (hp395 : p ≤ 395) :
    ∃ r : ℕ, r < p ∧ ∀ n ∈ candidate, n % p ≠ r := by
  by_cases hp149 : p < 149
  · refine ⟨0, hp.pos, ?_⟩
    intro n hn heq
    have hd : p ∣ n := Nat.dvd_of_mod_eq_zero heq
    have he : p = n := (Nat.prime_dvd_prime_iff_eq hp (candidate_prime hn)).mp hd
    have hbound := candidate_bounds hn
    omega
  · have hmem : p ∈ Finset.Icc 149 395 := Finset.mem_Icc.mpr ⟨by omega, hp395⟩
    obtain ⟨hr, havoid⟩ := missing_certificate p hmem hp
    refine ⟨missing p, hr, ?_⟩
    intro n hn hmod
    have hn' : n ∈ Finset.Icc 149 2971 ∧
        Nat.Coprime 1922760350154212639070 n := by
      simpa only [candidate, Finset.mem_filter] using hn
    have hbound := Finset.mem_Icc.mp hn'.1
    have hquot : n / p ≤ 20 := by
      have hh : n / p < 21 := (Nat.div_lt_iff_lt_mul hp.pos).2 (by omega)
      omega
    have he : missing p + (n / p) * p = n := by
      have hh := Nat.mod_add_div n p
      rw [hmod] at hh
      simpa only [Nat.mul_comm] using hh
    have hbad := havoid (n / p) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hquot⟩)
    rw [he] at hbad
    exact hbad hbound.1 hbound.2 hn'.2

/-- The certified 395-element tuple avoids a residue modulo every prime. -/
theorem candidate_admissible : Admissible candidate := by
  intro p hp
  by_cases hp395 : p ≤ 395
  · obtain ⟨r, hr, hmiss⟩ := missing_for_small_prime hp hp395
    have hsub : setResidues p candidate ⊆ (Finset.range p).erase r := by
      intro a ha
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_erase.mpr
        ⟨hmiss n hn, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hr), Finset.card_range] at hc
    omega
  · have hc : (setResidues p candidate).card ≤ candidate.card := Finset.card_image_le
    rw [candidate_card] at hc
    omega

/-- An admissible 395-tuple in a range of diameter `2822`. -/
theorem exists_admissible_tuple :
    ∃ S : Finset ℕ, S.card = 395 ∧ Admissible S ∧
      ∀ a ∈ S, 149 ≤ a ∧ a ≤ 2971 :=
  ⟨candidate, candidate_card, candidate_admissible, fun _ hn => candidate_bounds hn⟩

/-- Arbitrarily late consecutive prime gaps are at most `2822`. -/
theorem cofinal_bounded_prime_gaps_2822 :
    ∀ N : ℕ, ∃ m ≥ N, primeGap m ≤ 2822 := by
  have hgap := cofinal_gap_le_of_tuple (lo := 149) (hi := 2971)
    (fun a ha => candidate_bounds ha)
    (Maynard.SixthBoundedGaps.dhl_395_2 candidate candidate_card candidate_admissible)
  simpa using hgap

/-- One positive even gap at most `2822` occurs infinitely often. -/
theorem exists_repeated_even_gap :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2822 ∧ Even d ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, primeGap (n i) = d :=
  Maynard.ExplicitGap.exists_repeated_even_gap_of_cofinal_bound 2822
    cofinal_bounded_prime_gaps_2822

#print axioms candidate_card
#print axioms missing_certificate
#print axioms candidate_prime
#print axioms candidate_admissible
#print axioms exists_admissible_tuple
#print axioms cofinal_bounded_prime_gaps_2822
#print axioms exists_repeated_even_gap

end Maynard.SixthOptimizedTuple
