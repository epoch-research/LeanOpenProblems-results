import FormalConjecturesUtil

/-!
# Quantitative parameters for local heavy-path extraction

The fixed finite forbidden sets in the heavy-path argument cost one path per
vertex in each internally-disjoint endpoint fiber, and one endpoint per vertex.
The estimates here choose the path multiplicity and the maximum-degree cutoff
in the correct order.  They do not assert a graph-theoretic embedding lemma.
-/

namespace Erdos571.HeavyParameters29

/-- A positive-density endpoint reservoir continues to provide an arbitrarily
large fixed coefficient after deleting a bounded forbidden set at both the
path and endpoint levels.  The cutoff is uniform in every positive exponent. -/
theorem exists_parameters (η : ℝ) (hη : 0 < η) (C S H : ℕ) :
    ∃ M D₀ : ℕ, H < M ∧ S < M ∧ 0 < D₀ ∧
      ∀ (D b z k : ℕ), D₀ ≤ D → z ≤ S → 1 ≤ k →
        η * (D : ℝ) ^ k ≤ (b : ℝ) →
        C * D ^ k < (M - z) * (b - z) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * ((C : ℝ) + 1) / η)
  obtain ⟨d, hd⟩ := exists_nat_gt (2 * (S : ℝ) / η)
  refine ⟨S + H + m + 1, d + 1, by omega, by omega, by omega, ?_⟩
  intro D b z k hD hz hk hb
  have hDpos : 0 < D := by omega
  have hDone : (1 : ℝ) ≤ D := by exact_mod_cast hDpos
  have hDpow : (D : ℝ) ≤ (D : ℝ) ^ k := by
    simpa using Real.rpow_le_rpow_of_exponent_le hDone (by exact_mod_cast hk : (1 : ℝ) ≤ k)
  have hdD : (d : ℝ) < D := by exact_mod_cast (show d < D by omega)
  have hSz : (z : ℝ) ≤ S := by exact_mod_cast hz
  have hSsmall : 2 * (S : ℝ) < η * (D : ℝ) ^ k := by
    have hd' : 2 * (S : ℝ) < (d : ℝ) * η := (div_lt_iff₀ hη).mp hd
    nlinarith [mul_le_mul_of_nonneg_left hDpow hη.le]
  have hzb : z ≤ b := by
    have hzbr : (z : ℝ) ≤ b := by linarith
    exact_mod_cast hzbr
  have hhalf : η * (D : ℝ) ^ k / 2 ≤ (b - z : ℕ) := by
    rw [Nat.cast_sub hzb]
    linarith
  have hm' : 2 * ((C : ℝ) + 1) < (m : ℝ) * η := (div_lt_iff₀ hη).mp hm
  have hml : m ≤ S + H + m + 1 - z := by omega
  have hM : 0 ≤ ((S + H + m + 1 - z : ℕ) : ℝ) := by positivity
  have hfac : (C : ℝ) + 1 < ((S + H + m + 1 - z : ℕ) : ℝ) * η / 2 := by
    have hmlr : (m : ℝ) ≤ ((S + H + m + 1 - z : ℕ) : ℝ) := by exact_mod_cast hml
    nlinarith
  have hp : 0 < (D : ℝ) ^ k := pow_pos (by exact_mod_cast hDpos) k
  have hmul := mul_le_mul_of_nonneg_left hhalf hM
  have hstrict : (C : ℝ) * (D : ℝ) ^ k <
      ((S + H + m + 1 - z : ℕ) : ℝ) * ((b - z : ℕ) : ℝ) := by
    nlinarith [mul_lt_mul_of_pos_right hfac hp]
  exact_mod_cast hstrict

/-- Finset form: deleting endpoint vertices need not remove exactly the full
forbidden-set cardinality, so the actual surviving reservoir is at least as
large as the numerical estimate. -/
theorem exists_parameters_finset (η : ℝ) (hη : 0 < η) (C S H : ℕ) :
    ∃ M D₀ : ℕ, H < M ∧ S < M ∧ 0 < D₀ ∧
      ∀ {V : Type*} [DecidableEq V] (D k : ℕ) (B Z : Finset V),
        D₀ ≤ D → Z.card ≤ S → 1 ≤ k →
        η * (D : ℝ) ^ k ≤ (B.card : ℝ) →
        C * D ^ k < (M - Z.card) * (B \ Z).card := by
  obtain ⟨M, D₀, hH, hS, hD₀, h⟩ := exists_parameters η hη C S H
  refine ⟨M, D₀, hH, hS, hD₀, ?_⟩
  intro V _ D k B Z hD hZ hk hB
  exact (h D B.card Z.card k hD hZ hk hB).trans_le
    (Nat.mul_le_mul_left _ (Finset.le_card_sdiff Z B))

/-- A target-only bound for both the initial reservoir star and every residual
broom of length at most `ell`. -/
def extractionCoefficient (p q ell R : ℕ) : ℕ :=
  R + q + q * p * (ell + 1) ^ 2 + (ell + 1) * p * ell + 1

theorem le_extractionCoefficient_left (p q ell R : ℕ) :
    R ≤ extractionCoefficient p q ell R := by
  unfold extractionCoefficient
  omega

theorem le_extractionCoefficient_right (p q ell R : ℕ) :
    q ≤ extractionCoefficient p q ell R := by
  unfold extractionCoefficient
  omega

theorem broom_coefficient_le (p q ell R r : ℕ) (hr : r ≤ ell) :
    q * p * (r + 1) ^ 2 + (r + 1) * (p - 1) * r ≤
      extractionCoefficient p q ell R := by
  have h₁ : q * p * (r + 1) ^ 2 ≤ q * p * (ell + 1) ^ 2 := by gcongr
  have h₂ : (r + 1) * (p - 1) * r ≤ (ell + 1) * p * ell := by gcongr; omega
  unfold extractionCoefficient
  omega

end Erdos571.HeavyParameters29
