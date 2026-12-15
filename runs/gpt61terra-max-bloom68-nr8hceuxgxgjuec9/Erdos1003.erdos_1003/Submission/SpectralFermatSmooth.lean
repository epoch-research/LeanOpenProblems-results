import Submission.Partial

/-!
# Collisions with a Fermat-smooth odd member

This is the zero-non-Fermat-factor case of the independent spectral investigation.
No squarefreeness is assumed for the odd member. It does not settle Erdős 1003.
-/

namespace Erdos1003.Spectral

open scoped Nat
open Finset Nat
open Erdos1003.Partial

/-- An odd integer supported on prime Fermat numbers has normalized totient
strictly above one half, regardless of the exponents of its prime factors. -/
theorem odd_fermat_support_gt_half {n : ℕ} (hnodd : Odd n)
    (hsmooth : ∀ p ∈ n.primeFactors, ∃ i : ℕ, p = Nat.fermatNumber i) :
    n < 2 * Nat.totient n := by
  let T : Finset ℕ := (Finset.range (n+1)).image Nat.fermatNumber
  let f : ℕ → ℚ := fun p => 1 - (p : ℚ)⁻¹
  have hsub : n.primeFactors ⊆ T := by
    intro p hp
    obtain ⟨hprime, hdiv, hnne⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨i, hi⟩ := hsmooth p hp
    have hip : i ≤ p := by
      rw [hi]
      exact Nat.fermatNumber_strictMono.id_le i
    have hpn : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hnne) hdiv
    change p ∈ (Finset.range (n+1)).image Nat.fermatNumber
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hi.symm⟩
  have hnonneg : ∀ p ∈ T, 0 ≤ f p := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hpos : (0 : ℚ) < (Nat.fermatNumber i : ℚ) := by
      exact_mod_cast (show 0 < Nat.fermatNumber i from by have := Nat.two_lt_fermatNumber i; omega)
    have hone : (1 : ℚ) ≤ (Nat.fermatNumber i : ℚ) := by
      exact_mod_cast (show 1 ≤ Nat.fermatNumber i from by have := Nat.two_lt_fermatNumber i; omega)
    dsimp [f]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hone)
  have hleone : ∀ p ∈ T, p ∉ n.primeFactors → f p ≤ 1 := by
    intro p hp hnot
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hpos : (0 : ℚ) < (Nat.fermatNumber i : ℚ) := by
      exact_mod_cast (show 0 < Nat.fermatNumber i from by have := Nat.two_lt_fermatNumber i; omega)
    dsimp [f]
    linarith [inv_nonneg.mpr (le_of_lt hpos)]
  have hprodle := Finset.prod_le_prod_of_subset_of_le_one (f := f) hsub hnonneg hleone
  have hprodhalf : (1 / 2 : ℚ) < ∏ p ∈ T, f p := by
    dsimp [T, f]
    rw [Finset.prod_image (by exact Nat.fermatNumber_injective.injOn)]
    exact fermat_product_gt_half (n+1)
  have hφ := Nat.totient_eq_mul_prod_factors n
  have hnpos : 0 < n := hnodd.pos
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hnpos
  have hratio : (1 / 2 : ℚ) < ∏ p ∈ n.primeFactors, f p := lt_of_lt_of_le hprodhalf hprodle
  have : (n : ℚ) < 2 * (Nat.totient n : ℚ) := by
    dsimp [f] at hratio
    nlinarith
  exact_mod_cast this

/-- Complete zero-non-Fermat classification, with arbitrary prime powers on
the odd side and no Fermat primality assumptions beyond support membership. -/
theorem fermat_smooth_odd_collision_exact (n : ℕ) :
    (Nat.totient n = Nat.totient (n+1) ∧
      ((Odd n ∧ ∀ p ∈ n.primeFactors, ∃ i : ℕ, p = Nat.fermatNumber i) ∨
       (Even n ∧ ∀ p ∈ (n+1).primeFactors, ∃ i : ℕ, p = Nat.fermatNumber i))) ↔
      (n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255 ∨ n = 65535 ∨ n = 4294967295) := by
  constructor
  · rintro ⟨hphi, hF⟩
    apply collision_high_odd_density n hphi
    rcases hF with ⟨ho, hs⟩ | ⟨he, hs⟩
    · exact Or.inl ⟨ho, odd_fermat_support_gt_half ho hs⟩
    · exact Or.inr ⟨he, odd_fermat_support_gt_half he.add_one hs⟩
  · intro hn
    obtain ⟨hphi, s, hpow⟩ := (power_two_common_value_exact n).mpr hn
    have hodd : Odd n := by
      rcases hn with h | h | h | h | h | h <;> subst n <;> norm_num
    refine ⟨hphi, Or.inl ⟨hodd, ?_⟩⟩
    intro p hp
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    exact fermat_factor_of_totient_power_two hodd hprime hdiv hpow

end Erdos1003.Spectral
