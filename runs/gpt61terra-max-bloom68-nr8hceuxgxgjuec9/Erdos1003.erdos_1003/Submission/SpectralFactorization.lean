import Submission.SpectralEuler

/-!
# Decomposing normalized totients into spectral factors

The Euler factors of a positive integer split exactly into the factor of two,
the finitely many non-Fermat odd primes, and the selected Fermat factors.
-/

namespace Erdos1003.Spectral

open scoped Nat Topology
open Finset Filter

/-- The Boolean selector of Fermat numbers that are prime divisors of `n`. -/
def fermatSelector (n j : ℕ) : Bool := decide (Nat.fermatNumber j ∈ n.primeFactors)

/-- The Boolean selector of the non-Fermat prime support. -/
def nonFermatSelector (n p : ℕ) : Bool := decide (p ∈ nonFermatSupport n)

lemma fermatSelector_prime {n j : ℕ} (hj : fermatSelector n j = true) :
    Nat.Prime (Nat.fermatNumber j) := by
  have hm : Nat.fermatNumber j ∈ n.primeFactors := of_decide_eq_true hj
  exact (Nat.mem_primeFactors.mp hm).1

lemma nonFermatSupport_odd_prime {n p : ℕ} (hp : p ∈ nonFermatSupport n) :
    Nat.Prime p ∧ p ≠ 2 := by
  have h := mem_nonFermatSupport.mp hp
  exact ⟨(Nat.mem_primeFactors.mp h.1).1, h.2.1⟩

lemma fermatSelector_false_above (n : ℕ) {j : ℕ} (hj : n+1 ≤ j) :
    fermatSelector n j = false := by
  apply decide_eq_false_iff_not.mpr
  intro hm
  obtain ⟨_, hdiv, hn⟩ := Nat.mem_primeFactors.mp hm
  have hFle : Nat.fermatNumber j ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
  have hjle : j ≤ Nat.fermatNumber j := Nat.fermatNumber_strictMono.id_le j
  omega

lemma fermatLimit_selector_eq_partial (n : ℕ) :
    fermatLimit (fermatSelector n) = fermatPartial (fermatSelector n) (n+1) := by
  apply fermatLimit_eq_partial_of_eventually_false
  intro j hj
  exact fermatSelector_false_above n hj

/-- Finite list of Fermat indices which actually divide `n`. -/
def fermatIndexSupport (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter (fun j => fermatSelector n j = true)

/-- The image of the selected indices is exactly the Fermat-prime part of the
prime support of `n`. -/
theorem fermatIndexSupport_image (n : ℕ) :
    (fermatIndexSupport n).image Nat.fermatNumber =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∉ nonFermatSupport n) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    have hj' := (Finset.mem_filter.mp hj).2
    have hp : Nat.fermatNumber j ∈ n.primeFactors := of_decide_eq_true hj'
    apply Finset.mem_filter.mpr
    refine ⟨hp, ?_, ?_⟩
    · have := Nat.two_lt_fermatNumber j
      omega
    · intro hn
      exact (mem_nonFermatSupport.mp hn).2.2 ⟨j, rfl⟩
  · intro hp
    obtain ⟨hp, hp2, hpNF⟩ := Finset.mem_filter.mp hp
    have hF : ∃ j, p = Nat.fermatNumber j := by
      by_contra hn
      exact hpNF (mem_nonFermatSupport.mpr ⟨hp, hp2, hn⟩)
    obtain ⟨j, hj⟩ := hF
    have hjle : j ≤ p := by rw [hj]; exact Nat.fermatNumber_strictMono.id_le j
    have hpn : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
      (Nat.mem_primeFactors.mp hp).2.1
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, hj.symm⟩
    simp [fermatSelector, ← hj, hp]

lemma primeEulerFactor_fermat (j : ℕ) :
    primeEulerFactor (Nat.fermatNumber j) = fermatFactor j := by
  have hp : (0:ℝ) < (fermatPower j : ℝ) + 1 := by
    have := fermatPower_ge_two j
    linarith
  rw [primeEulerFactor, fermatFactor_eq, fermatNumber_eq_power_add_one]
  push_cast
  field_simp
  <;> ring

/-- The finite Fermat-prime Euler product is the corresponding selected
infinite product: no selected factors occur past the cutoff `n+1`. -/
theorem primeEulerProd_fermatIndexSupport (n : ℕ) :
    primeEulerProd ((fermatIndexSupport n).image Nat.fermatNumber) =
      fermatLimit (fermatSelector n) := by
  rw [fermatLimit_selector_eq_partial]
  unfold primeEulerProd fermatIndexSupport fermatPartial
  rw [Finset.prod_image Nat.fermatNumber_injective.injOn]
  simp_rw [primeEulerFactor_fermat]
  rw [Finset.prod_filter]

lemma primeEulerFactor_two : primeEulerFactor 2 = (1/2 : ℝ) := by
  norm_num [primeEulerFactor]

/-- Exact factorization of the prime-support Euler product. -/
theorem primeEulerProd_factorization (n : ℕ) (hn : 0 < n) :
    primeEulerProd n.primeFactors =
      (if 2 ∣ n then (1/2 : ℝ) else 1) *
        primeEulerProd (nonFermatSupport n) * fermatLimit (fermatSelector n) := by
  classical
  let S := n.primeFactors
  let NF := nonFermatSupport n
  let FS := (fermatIndexSupport n).image Nat.fermatNumber
  have hNF : (S.erase 2).filter (fun p => p ∈ NF) = NF := by
    ext p
    constructor
    · intro hp
      exact (Finset.mem_filter.mp hp).2
    · intro hp
      have hh := mem_nonFermatSupport.mp hp
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_erase.mpr ⟨hh.2.1, hh.1⟩, hp⟩
  have hFS : (S.erase 2).filter (fun p => p ∉ NF) = FS := by
    dsimp only [FS]
    rw [fermatIndexSupport_image]
    ext p
    constructor
    · intro hp
      obtain ⟨hpS, hpNF⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp2, hpS⟩ := Finset.mem_erase.mp hpS
      exact Finset.mem_filter.mpr ⟨hpS, hp2, hpNF⟩
    · intro hp
      obtain ⟨hpS, hp2, hpNF⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, hpS⟩, hpNF⟩
  have hsplit : primeEulerProd (S.erase 2) = primeEulerProd NF * primeEulerProd FS := by
    have hh := Finset.prod_filter_mul_prod_filter_not (S.erase 2) (fun p => p ∈ NF)
      primeEulerFactor
    change primeEulerProd ((S.erase 2).filter (fun p => p ∈ NF)) *
      primeEulerProd ((S.erase 2).filter (fun p => p ∉ NF)) = primeEulerProd (S.erase 2) at hh
    rw [hNF, hFS] at hh
    exact hh.symm
  have hFSprod : primeEulerProd FS = fermatLimit (fermatSelector n) :=
    primeEulerProd_fermatIndexSupport n
  have htwo : 2 ∈ S ↔ 2 ∣ n := by
    simp [S, Nat.mem_primeFactors, Nat.prime_two, hn.ne']
  by_cases h2 : 2 ∈ S
  · have he := Finset.prod_erase_mul S primeEulerFactor h2
    change primeEulerProd (S.erase 2) * primeEulerFactor 2 = primeEulerProd S at he
    rw [hsplit, hFSprod, primeEulerFactor_two] at he
    simp only [htwo.mp h2, ↓reduceIte]
    dsimp [S, NF] at he ⊢
    nlinarith
  · have hnot : ¬ 2 ∣ n := fun hh => h2 (htwo.mpr hh)
    have herase : S.erase 2 = S := Finset.erase_eq_of_notMem h2
    rw [herase, hFSprod] at hsplit
    simp only [hnot, ↓reduceIte, one_mul]
    exact hsplit

/-- Euler's formula rewritten as the real normalized totient. -/
theorem normalizedTotient_cast_eq_primeEulerProd {n : ℕ} (hn : 0 < n) :
    (normalizedTotient n : ℝ) = primeEulerProd n.primeFactors := by
  have hφ := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  have hφ' : (Nat.totient n : ℝ) = (n:ℝ) * primeEulerProd n.primeFactors := by
    simpa [primeEulerProd, primeEulerFactor] using hφ
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [normalizedTotient, Rat.cast_div, Rat.cast_natCast, hφ', mul_div_cancel_left₀ _ hnR]

/-- Normalized totient split into parity, non-Fermat, and Fermat components. -/
theorem normalizedTotient_spectral_factorization {n : ℕ} (hn : 0 < n) :
    (normalizedTotient n : ℝ) =
      (if 2 ∣ n then (1/2 : ℝ) else 1) *
        primeEulerProd (nonFermatSupport n) * fermatLimit (fermatSelector n) := by
  rw [normalizedTotient_cast_eq_primeEulerProd hn, primeEulerProd_factorization n hn]

end Erdos1003.Spectral
