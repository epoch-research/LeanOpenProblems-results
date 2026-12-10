import Submission.Rooted

/-!
# Arithmetic surjectivity of rooted construction densities

Every rational density at least one is obtained by a finite operation word.
The proof is purely arithmetic: strong induction on the sum of a natural
numerator and a positive denominator, without requiring them to be coprime.
For densities in `(1, 2)`, Euclidean division with a positive remainder gives
the inverse of a subdivision/apex step.  Densities at least two are reduced
by the densification step (the word entry `0`).
-/

namespace Erdos571.Rooted.BalancedModel

/-- Euclidean surjectivity for natural numerators and positive denominators.
No coprimality hypothesis is needed. -/
theorem exists_wordDensity_nat (p q : ℕ) (hq : 0 < q) (hpq : q ≤ p) :
    ∃ w : List ℕ, wordDensity w = (p : ℚ) / q := by
  generalize hn : p + q = n
  induction n using Nat.strong_induction_on generalizing p q with
  | h n ih =>
    by_cases hp : p = q
    · subst p
      refine ⟨[], ?_⟩
      simp [wordDensity, ne_of_gt hq]
    by_cases hlarge : 2 * q ≤ p
    · -- The entry zero sends a density to that density plus one.
      obtain ⟨w, hw⟩ := ih (p - q + q) (by omega) (p - q) q hq (by omega) rfl
      refine ⟨0 :: w, ?_⟩
      have hq0 : (q : ℚ) ≠ 0 := by positivity
      rw [wordDensity, hw]
      simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero, div_one]
      rw [Nat.cast_sub hpq]
      field_simp [hq0]
      ring
    · -- Write q = m*a + r with 1 ≤ r ≤ a, where a = p-q.
      let a := p - q
      have ha : 0 < a := by dsimp [a]; omega
      have haq : a < q := by dsimp [a]; omega
      have hpa : p = q + a := by dsimp [a]; omega
      let m := (q - 1) / a
      let r := (q - 1) % a + 1
      have hr : 0 < r := by dsimp [r]; omega
      have hra : r ≤ a := by
        have hmod := Nat.mod_lt (q - 1) ha
        dsimp [r]
        omega
      have hqr : q = m * a + r := by
        have hdiv := Nat.div_add_mod (q - 1) a
        rw [Nat.mul_comm a] at hdiv
        dsimp [m, r]
        omega
      obtain ⟨w, hw⟩ := ih (a + r) (by omega) a r hr hra rfl
      refine ⟨m :: w, ?_⟩
      have hr0 : (r : ℚ) ≠ 0 := by positivity
      have hq0 : (q : ℚ) ≠ 0 := by positivity
      have hqr' : (q : ℚ) = (m : ℚ) * a + r := by exact_mod_cast hqr
      have hpa' : (p : ℚ) = (q : ℚ) + a := by exact_mod_cast hpa
      rw [wordDensity, hw]
      apply (div_eq_div_iff (by positivity) hq0).2
      rw [hpa', hqr']
      field_simp [hr0]
      ring

/-- Every rational density at least one is realized by an operation word. -/
theorem exists_wordDensity (ρ : ℚ) (hρ : 1 ≤ ρ) :
    ∃ w : List ℕ, wordDensity w = ρ := by
  have hn : 0 ≤ ρ.num := Rat.num_nonneg.mpr (by linarith)
  have hnum : (ρ.num.natAbs : ℚ) = ρ.num := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg hn)
  have hrepr : (ρ.num.natAbs : ℚ) / ρ.den = ρ := by
    rw [hnum, Rat.num_div_den]
  have hd : (0 : ℚ) < ρ.den := by exact_mod_cast ρ.den_pos
  have hpq : ρ.den ≤ ρ.num.natAbs := by
    have h : (1 : ℚ) ≤ (ρ.num.natAbs : ℚ) / ρ.den := by
      simpa only [hrepr] using hρ
    exact_mod_cast (one_le_div hd).mp h
  obtain ⟨w, hw⟩ := exists_wordDensity_nat ρ.num.natAbs ρ.den ρ.den_pos hpq
  exact ⟨w, hw.trans hrepr⟩

/-- Every rational exponent in `[1, 2)` is realized, together with its exact
corresponding density `1 / (2 - α)`. -/
theorem exists_wordDensity_exponent (α : ℚ) (hα1 : 1 ≤ α) (hα2 : α < 2) :
    ∃ w : List ℕ, wordDensity w = 1 / (2 - α) ∧
      2 - (wordDensity w)⁻¹ = α := by
  have hd : 0 < 2 - α := sub_pos.mpr hα2
  have hρ : (1 : ℚ) ≤ 1 / (2 - α) := (one_le_div hd).mpr (by linarith)
  obtain ⟨w, hw⟩ := exists_wordDensity (1 / (2 - α)) hρ
  refine ⟨w, hw, ?_⟩
  rw [hw, one_div, inv_inv]
  ring

end Erdos571.Rooted.BalancedModel
