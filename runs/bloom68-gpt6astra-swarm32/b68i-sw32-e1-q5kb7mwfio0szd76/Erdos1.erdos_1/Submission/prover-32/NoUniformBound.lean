import FormalConjecturesUtil

namespace NoUniformBound

/-- A family with an arbitrarily small normalized bound contradicts any
uniform positive exponential lower bound. The hypothesis uses only naturals. -/
theorem of_nat_family (P : Finset ℕ → ℕ → Prop) (K : ℕ)
    (hfamily : ∀ k : ℕ, ∃ (N : ℕ) (A : Finset ℕ),
      P A N ∧ N ≠ 0 ∧ k * N ≤ K * 2 ^ A.card) :
    ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ),
      P A N → N ≠ 0 → C * 2 ^ A.card < N) := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((K : ℝ) / C)
  have hkC : (K : ℝ) < (k : ℝ) * C := (div_lt_iff₀ hC).mp hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
    nlinarith
  obtain ⟨N, A, hA, hN, hsmall⟩ := hfamily k
  have hlarge := hbound N A hA hN
  have hsmall' : (k : ℝ) * (N : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ A.card := by
    exact_mod_cast hsmall
  have hp : (0 : ℝ) < (2 : ℝ) ^ A.card := pow_pos (by norm_num) _
  have hmul := mul_lt_mul_of_pos_left hlarge hkpos
  have hscale := mul_lt_mul_of_pos_right hkC hp
  nlinarith

end NoUniformBound

#print axioms NoUniformBound.of_nat_family
