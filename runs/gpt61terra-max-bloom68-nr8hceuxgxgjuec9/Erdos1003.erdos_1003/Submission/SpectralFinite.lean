import Submission.SpectralGap

/-!
# Finiteness of collisions with bounded non-Fermat support

The uniform normalized-totient gap forces neighboring inputs in a collision
into a bounded interval.  In particular, bounded odd-prime multiplicity of
the common totient suffices, with no restriction on Fermat prime factors.
-/

namespace Erdos1003.Spectral

open scoped Nat

/-- Divisibility preserves the non-Fermat prime-factor support when the larger
number is nonzero. -/
theorem nonFermatSupport_subset_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    nonFermatSupport a ⊆ nonFermatSupport b := by
  intro p hp
  rcases mem_nonFermatSupport.mp hp with ⟨hpa, hp2, hpf⟩
  have hpa' := Nat.mem_primeFactors.mp hpa
  apply mem_nonFermatSupport.mpr
  exact ⟨Nat.mem_primeFactors.mpr ⟨hpa'.1, dvd_trans hpa'.2.1 hab, hb⟩, hp2, hpf⟩

/-- The gap can be chosen to be a positive rational number.  This statement
asserts existence, not an algorithm for computing the witness. -/
theorem nonFermat_uniform_gap_rat (K L : ℕ) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ e o : ℕ, 0 < e → Even e → Odd o →
      (nonFermatSupport e).card ≤ K → (nonFermatSupport o).card ≤ L →
      δ ≤ |normalizedTotient e - normalizedTotient o| := by
  obtain ⟨δ, hδ, hgap⟩ := nonFermat_uniform_gap_real K L
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨1 / ((N : ℚ) + 1), by positivity, ?_⟩
  intro e o hepos he ho hecard hocard
  apply Rat.cast_le (K := ℝ) |>.mp
  have h := hgap e o hepos he ho hecard hocard
  have hcast : ((1 / ((N : ℚ) + 1) : ℚ) : ℝ) < δ := by
    simpa using hN
  calc
    ((1 / ((N : ℚ) + 1) : ℚ) : ℝ) ≤ δ := hcast.le
    _ ≤ |(normalizedTotient e : ℝ) - (normalizedTotient o : ℝ)| := h
    _ = (|normalizedTotient e - normalizedTotient o| : ℚ) := by
      rw [Rat.cast_abs, Rat.cast_sub]

/-- For neighboring positive inputs with equal totients, the normalized gap is
at most the reciprocal of the larger input. -/
theorem collision_normalized_gap_le {n : ℕ} (hn : 0 < n)
    (hφ : Nat.totient n = Nat.totient (n+1)) :
    |(normalizedTotient n : ℝ) - (normalizedTotient (n+1) : ℝ)| ≤
      1 / ((n+1 : ℕ) : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnpR : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  have hdiff : (normalizedTotient n : ℝ) - (normalizedTotient (n+1) : ℝ) =
      (Nat.totient n : ℝ) / ((n : ℝ) * ((n+1 : ℕ) : ℝ)) := by
    simp only [normalizedTotient, Rat.cast_div, Rat.cast_natCast, ← hφ]
    push_cast
    field_simp [ne_of_gt hnR]
    <;> ring
  rw [hdiff, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hnR.le hnpR.le))]
  apply (div_le_div_iff₀ (mul_pos hnR hnpR) hnpR).mpr
  have ht : (Nat.totient n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.totient_le n
  nlinarith

/-- A bounded support on each neighboring input gives a uniform upper bound on
all collision indices. -/
theorem collisions_separately_bounded (A B : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, Nat.totient n = Nat.totient (n+1) →
      (nonFermatSupport n).card ≤ A → (nonFermatSupport (n+1)).card ≤ B → n < N := by
  let C := max A B
  obtain ⟨δ, hδ, hgap⟩ := nonFermat_uniform_gap_real C C
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, ?_⟩
  intro n hφ hleft hright
  have hn : 0 < n := by
    by_contra! hz
    have heq : n = 0 := by omega
    subst n
    norm_num at hφ
  have hleft' : (nonFermatSupport n).card ≤ C := hleft.trans (le_max_left _ _)
  have hright' : (nonFermatSupport (n+1)).card ≤ C := hright.trans (le_max_right _ _)
  have hlower : δ ≤ |(normalizedTotient n : ℝ) - (normalizedTotient (n+1) : ℝ)| := by
    rcases Nat.even_or_odd n with he | ho
    · exact hgap n (n+1) hn he he.add_one hleft' hright'
    · have hh := hgap (n+1) n (by omega) ho.add_one ho hright' hleft'
      simpa only [abs_sub_comm] using hh
  have hupper := collision_normalized_gap_le hn hφ
  by_contra! hlarge
  have hden : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hlarge 1
  have hrecip := one_div_le_one_div_of_le (show (0:ℝ) < (N:ℝ) + 1 by positivity) hden
  have hupper' : δ ≤ 1 / ((n : ℝ) + 1) := by simpa using hlower.trans hupper
  linarith

/-- Only finitely many collisions have separately bounded non-Fermat supports. -/
theorem collisions_separately_bounded_finite (A B : ℕ) :
    Set.Finite {n : ℕ | Nat.totient n = Nat.totient (n+1) ∧
      (nonFermatSupport n).card ≤ A ∧ (nonFermatSupport (n+1)).card ≤ B} := by
  obtain ⟨N, hN⟩ := collisions_separately_bounded A B
  apply (Set.finite_lt_nat N).subset
  intro n hn
  exact hN n hn.1 hn.2.1 hn.2.2

/-- Only finitely many collisions have bounded non-Fermat support in the
product of the two neighbors. -/
theorem collisions_bounded_nonFermat_finite (B : ℕ) :
    Set.Finite {n : ℕ | Nat.totient n = Nat.totient (n+1) ∧
      (nonFermatSupport (n*(n+1))).card ≤ B} := by
  apply (collisions_separately_bounded_finite B B).subset
  intro n hn
  have hnpos : 0 < n := by
    by_contra! hz
    have heq : n = 0 := by omega
    subst n
    norm_num at hn
  have hprod : n*(n+1) ≠ 0 := (Nat.mul_pos hnpos (by omega)).ne'
  refine ⟨hn.1, ?_, ?_⟩
  · exact (Finset.card_le_card (nonFermatSupport_subset_of_dvd hprod (dvd_mul_right n (n+1)))).trans hn.2
  · exact (Finset.card_le_card (nonFermatSupport_subset_of_dvd hprod (dvd_mul_left (n+1) n))).trans hn.2

/-- Bounded odd-prime-factor multiplicity of the common totient implies
finiteness, even with arbitrarily many Fermat prime factors in the inputs. -/
theorem collisions_bounded_oddOmega_finite (M : ℕ) :
    Set.Finite {n : ℕ | Nat.totient n = Nat.totient (n+1) ∧
      oddOmega (Nat.totient n) ≤ M} := by
  apply (collisions_separately_bounded_finite M M).subset
  intro n hn
  have hnpos : 0 < n := by
    by_contra! hz
    have heq : n = 0 := by omega
    subst n
    norm_num at hn
  refine ⟨hn.1, (nonFermat_count_le_oddOmega_totient hnpos).trans hn.2, ?_⟩
  have hh := nonFermat_count_le_oddOmega_totient (show 0 < n+1 by omega)
  rw [← hn.1] at hh
  exact hh.trans hn.2

end Erdos1003.Spectral
