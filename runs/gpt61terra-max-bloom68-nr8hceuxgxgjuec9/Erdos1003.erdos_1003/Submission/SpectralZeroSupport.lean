import Submission.SpectralFermatSmooth
import Submission.SpectralOddComplexity

/-!
# Quantitative separation and exact classification at zero non-Fermat support

The odd member is allowed arbitrary exponents and the even member is unrestricted.
The explicit spectral gap exploits the composite sixth Fermat number.  These
results are special cases; they do not prove finiteness of all collisions.
-/

namespace Erdos1003.Spectral

open scoped Nat
open Finset Nat
open Erdos1003.Partial

/-- An odd natural number has no non-Fermat prime divisors exactly when its
prime-factor support consists solely of Fermat numbers. -/
theorem odd_fermat_smooth_iff_nonFermat_zero {n : ℕ} (hnodd : Odd n) :
    (∀ p ∈ n.primeFactors, ∃ i : ℕ, p = Nat.fermatNumber i) ↔
      (nonFermatSupport n).card = 0 := by
  rw [Finset.card_eq_zero]
  constructor
  · intro hs
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hp' := mem_nonFermatSupport.mp hp
    exact hp'.2.2 (hs p hp'.1)
  · intro he p hp
    have hpne : p ≠ 2 := by
      intro h
      subst p
      exact hnodd.not_two_dvd_nat (Nat.mem_primeFactors.mp hp).2.1
    by_contra hs
    have hmem : p ∈ nonFermatSupport n :=
      mem_nonFermatSupport.mpr ⟨hp, hpne, hs⟩
    simpa [he] using hmem

/-- The omitted composite Fermat factor `F_5` gives a uniform quantitative
improvement on one half. The inequality is independent of the exponents in `n`. -/
theorem odd_fermat_normalized_gt_half_plus {n : ℕ} (hnodd : Odd n)
    (hsmooth : ∀ p ∈ n.primeFactors, ∃ i : ℕ, p = Nat.fermatNumber i) :
    (1 / 2 : ℚ) + 1 / (2^33 : ℚ) < (Nat.totient n : ℚ) / n := by
  let R := max (n+1) 6
  let U : Finset ℕ := (Finset.range R).image Nat.fermatNumber
  let T : Finset ℕ := U.erase (Nat.fermatNumber 5)
  let f : ℕ → ℚ := fun p => 1 - (p : ℚ)⁻¹
  have hsub : n.primeFactors ⊆ T := by
    intro p hp
    obtain ⟨hprime, hdiv, hnne⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨i, hi⟩ := hsmooth p hp
    have hip : i ≤ p := by
      rw [hi]
      exact Nat.fermatNumber_strictMono.id_le i
    have hpn : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hnne) hdiv
    apply Finset.mem_erase.mpr
    constructor
    · intro hp5
      apply fermat_five_not_prime
      simpa [hp5] using hprime
    · change p ∈ (Finset.range R).image Nat.fermatNumber
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_range.mpr ?_, hi.symm⟩
      dsimp [R]
      have hle : n+1 ≤ max (n+1) 6 := le_max_left _ _
      omega
  have hnonneg : ∀ p ∈ T, 0 ≤ f p := by
    intro p hp
    have hpU : p ∈ U := (Finset.mem_erase.mp hp).2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpU
    have hone : (1 : ℚ) ≤ (Nat.fermatNumber i : ℚ) := by
      exact_mod_cast (show 1 ≤ Nat.fermatNumber i from by have := Nat.two_lt_fermatNumber i; omega)
    dsimp [f]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hone)
  have hleone : ∀ p ∈ T, p ∉ n.primeFactors → f p ≤ 1 := by
    intro p hp hnot
    have hpU : p ∈ U := (Finset.mem_erase.mp hp).2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpU
    have hpos : (0 : ℚ) < (Nat.fermatNumber i : ℚ) := by
      exact_mod_cast (show 0 < Nat.fermatNumber i from by have := Nat.two_lt_fermatNumber i; omega)
    dsimp [f]
    linarith [inv_nonneg.mpr (le_of_lt hpos)]
  have hprodle := Finset.prod_le_prod_of_subset_of_le_one (f := f) hsub hnonneg hleone
  have h5 : Nat.fermatNumber 5 ∈ U := by
    apply Finset.mem_image.mpr
    refine ⟨5, Finset.mem_range.mpr ?_, rfl⟩
    dsimp [R]
    have hle : 6 ≤ max (n+1) 6 := le_max_right _ _
    omega
  have hfull : (1 / 2 : ℚ) < ∏ p ∈ U, f p := by
    dsimp [U, f]
    rw [Finset.prod_image (by exact Nat.fermatNumber_injective.injOn)]
    exact fermat_product_gt_half R
  have hmul : (1 / 2 : ℚ) < (∏ p ∈ T, f p) * f (Nat.fermatNumber 5) := by
    rw [show T = U.erase (Nat.fermatNumber 5) from rfl, Finset.prod_erase_mul U f h5]
    exact hfull
  have hf5 : f (Nat.fermatNumber 5) = (4294967296 : ℚ) / 4294967297 := by
    norm_num [f, Nat.fermatNumber]
  rw [hf5] at hmul
  have hT : (1 / 2 : ℚ) + 1 / (2^33 : ℚ) < ∏ p ∈ T, f p := by
    norm_num at hmul ⊢
    linarith
  have hratio : (1 / 2 : ℚ) + 1 / (2^33 : ℚ) < ∏ p ∈ n.primeFactors, f p :=
    lt_of_lt_of_le hT hprodle
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hnodd.pos
  apply (lt_div_iff₀ hnQ).mpr
  have hφ := Nat.totient_eq_mul_prod_factors n
  change (Nat.totient n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, f p at hφ
  rw [hφ]
  nlinarith

/-- The zero-non-Fermat case of the spectral-gap theorem, with an explicit
rational gap. There is no support restriction on the positive even member. -/
theorem zero_nonFermat_uniform_gap {e o : ℕ} (he : Even e) (hep : 0 < e)
    (ho : Odd o) (hzero : (nonFermatSupport o).card = 0) :
    (1 / (2^33) : ℚ) < (Nat.totient o : ℚ) / o - (Nat.totient e : ℚ) / e := by
  have hs := (odd_fermat_smooth_iff_nonFermat_zero ho).mpr hzero
  have hoq := odd_fermat_normalized_gt_half_plus ho hs
  have heq : (Nat.totient e : ℚ) / e ≤ 1 / 2 := by
    have hepQ : (0 : ℚ) < e := by exact_mod_cast hep
    apply (div_le_iff₀ hepQ).mpr
    have heN := even_totient_le_half he
    have heQ : (2 : ℚ) * Nat.totient e ≤ e := by exact_mod_cast heN
    linarith
  linarith

/-- Exact collision classification when the odd member has zero distinct
non-Fermat prime factors. The even member is unrestricted. -/
theorem collision_odd_nonFermat_zero_exact (n : ℕ) :
    (Nat.totient n = Nat.totient (n+1) ∧
      ((Odd n ∧ (nonFermatSupport n).card = 0) ∨
       (Even n ∧ (nonFermatSupport (n+1)).card = 0))) ↔
      (n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255 ∨ n = 65535 ∨ n = 4294967295) := by
  constructor
  · rintro ⟨hphi, h⟩
    apply (fermat_smooth_odd_collision_exact n).mp
    refine ⟨hphi, ?_⟩
    rcases h with ⟨ho, hz⟩ | ⟨he, hz⟩
    · exact Or.inl ⟨ho, (odd_fermat_smooth_iff_nonFermat_zero ho).mpr hz⟩
    · exact Or.inr ⟨he, (odd_fermat_smooth_iff_nonFermat_zero he.add_one).mpr hz⟩
  · intro hlist
    obtain ⟨hphi, h⟩ := (fermat_smooth_odd_collision_exact n).mpr hlist
    refine ⟨hphi, ?_⟩
    rcases h with ⟨ho, hs⟩ | ⟨he, hs⟩
    · exact Or.inl ⟨ho, (odd_fermat_smooth_iff_nonFermat_zero ho).mp hs⟩
    · exact Or.inr ⟨he, (odd_fermat_smooth_iff_nonFermat_zero he.add_one).mp hs⟩

/-- The zero odd-part complexity specialization of bounded-complexity finiteness,
with the six indices listed exactly. -/
theorem collision_oddOmega_zero_exact (n : ℕ) :
    (Nat.totient n = Nat.totient (n+1) ∧ oddOmega (Nat.totient n) = 0) ↔
      (n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255 ∨ n = 65535 ∨ n = 4294967295) := by
  constructor
  · rintro ⟨hphi, hz⟩
    have hn : 0 < n := by
      by_contra! hh
      have : n = 0 := by omega
      subst n
      norm_num at hphi
    have hφne : Nat.totient n ≠ 0 := (Nat.totient_pos.mpr hn).ne'
    exact (power_two_common_value_exact n).mp
      ⟨hphi, (oddOmega_eq_zero_iff_power_two hφne).mp hz⟩
  · intro hlist
    obtain ⟨hphi, hp⟩ := (power_two_common_value_exact n).mpr hlist
    have hn : 0 < n := by rcases hlist with h | h | h | h | h | h <;> omega
    have hφne : Nat.totient n ≠ 0 := (Nat.totient_pos.mpr hn).ne'
    exact ⟨hphi, (oddOmega_eq_zero_iff_power_two hφne).mpr hp⟩

/-- In particular the zero odd-part complexity collision set is finite. -/
theorem collision_oddOmega_zero_finite :
    Set.Finite {n : ℕ | Nat.totient n = Nat.totient (n+1) ∧
      oddOmega (Nat.totient n) = 0} := by
  apply (Set.toFinite (↑({1, 3, 15, 255, 65535, 4294967295} : Finset ℕ))).subset
  intro n hn
  have hlist := (collision_oddOmega_zero_exact n).mp hn
  simpa using hlist

end Erdos1003.Spectral
