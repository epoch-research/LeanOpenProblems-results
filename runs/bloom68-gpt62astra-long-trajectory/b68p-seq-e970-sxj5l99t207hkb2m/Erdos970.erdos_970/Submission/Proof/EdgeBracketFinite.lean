import Submission.Proof.EdgeBracketWeights
import Submission.Proof.EdgeBracketBudget

/-! # Comparison on possibly different integer intervals and rows

At degree `r = 2*t`, the main-term width is precisely the mass of level
`r+1`. Relative row errors are paid with reciprocal-denominator weights,
whereas an absolute error is paid once per denominator.
-/

namespace Erdos970.Research.Brun.Edge
open Finset
noncomputable section

/-- Two nonnegative interval measures, different origins, lengths and row divisors,
and an arbitrary common model on simultaneous intersections. The only data
required are for subsets of size at most `2*t+1`. -/
theorem weighted_compare_degree {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hc₁ : ∀ p ∈ s, d₁.Coprime p)
    (hd₂ : 0 < d₂) (hc₂ : ∀ p ∈ s, d₂.Coprime p) (t : ℕ)
    {a₁ a₂ : ℤ} {m₁ m₂ : ℕ} {w₁ w₂ : ℤ → ℝ}
    (hw₁ : ∀ x ∈ Ico a₁ (a₁+m₁), 0 ≤ w₁ x) (hw₂ : ∀ x ∈ Ico a₂ (a₂+m₂), 0 ≤ w₂ x)
    {M e₁ e₂ : Finset ℕ → ℝ}
    (h₁ : ∀ A ∈ cut s (2*t+1), |livMass w₁ ∅ (d₁ * denom A) a₁ m₁ - M A| ≤ e₁ A)
    (h₂ : ∀ A ∈ cut s (2*t+1), |livMass w₂ ∅ (d₂ * denom A) a₂ m₂ - M A| ≤ e₂ A) :
    |livMass w₁ s d₁ a₁ m₁ - livMass w₂ s d₂ a₂ m₂| ≤
      (∑ A ∈ s.powersetCard (2*t+1), M A) + (∑ A ∈ cut s (2*t+1), e₁ A) +
        ∑ A ∈ cut s (2*t+1), e₂ A := by
  refine compare_brackets ?_ ?_ h₁ h₂
  · simpa only [empty_union] using weighted_block_bracket hs (disjoint_empty_left s) hd₁ hc₁ t a₁ m₁ w₁ hw₁
  · simpa only [empty_union] using weighted_block_bracket hs (disjoint_empty_left s) hd₂ hc₂ t a₂ m₂ w₂ hw₂

/-- Exact stopping-degree bound against the unit row. Only the weighted row
needs a hypothesis: the unit interval pays at most one point per modulus.
`T` is the real row length of the unit interval, not a natural quotient. -/
theorem weighted_unit_degree {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {d' d : ℕ} (hd' : 0 < d') (hc' : ∀ p ∈ s, d'.Coprime p)
    (hd : 0 < d) (hc : ∀ p ∈ s, d.Coprime p) (t : ℕ)
    {a' : ℤ} {m' : ℕ} {w : ℤ → ℝ} (hw : ∀ x ∈ Ico a' (a'+m'), 0 ≤ w x)
    (a : ℤ) (m : ℕ) {T E u : ℝ} (hT : (m : ℝ) / d = T)
    (hrow : ∀ A ∈ cut s (2*t+1), |livMass w ∅ (d' * denom A) a' m' - T / denom A| ≤
      E * T / denom A + u) :
    |livMass w s d' a' m' - (liv s d a m).card| ≤
      T * (∑ A ∈ s.powersetCard (2*t+1), (denom A : ℝ)⁻¹) +
      E * T * (∑ A ∈ cut s (2*t+1), (denom A : ℝ)⁻¹) + (u+1) * (cut s (2*t+1)).card := by
  have hunit (A : Finset ℕ) (hA : A ∈ cut s (2*t+1)) :
      |livMass (fun _ => 1) ∅ (d * denom A) a m - T / denom A| ≤ 1 := by
    have hpos : 0 < denom A := prod_pos fun p hp => (hs p ((mem_degreeCut.mp hA).1 hp)).pos
    simpa only [livMass_one, vol, prod_empty, mul_one, mul_zero, zero_add, Nat.cast_mul,
      ← div_div, hT] using approx_empty (d * denom A) (Nat.mul_pos hd hpos) (by simp) a m
  have h := weighted_compare_degree hs hd' hc' hd hc t hw (fun _ _ => zero_le_one) hrow hunit
  rw [livMass_one] at h
  refine h.trans (le_of_eq ?_)
  simp only [div_eq_mul_inv, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul', one_mul]
  ring

/-- If every retained product is at most `Q`, the cutoff costs at most `Q` unit
errors and `harmonic Q` relative error mass. The main gap pays only the
factorial-suppressed last level. -/
theorem weighted_unit_degree_bound {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {d' d : ℕ} (hd' : 0 < d') (hc' : ∀ p ∈ s, d'.Coprime p)
    (hd : 0 < d) (hc : ∀ p ∈ s, d.Coprime p) (t : ℕ)
    {a' : ℤ} {m' : ℕ} {w : ℤ → ℝ} (hw : ∀ x ∈ Ico a' (a'+m'), 0 ≤ w x)
    (a : ℤ) (m : ℕ) {T E u : ℝ} (hT : (m : ℝ) / d = T) (hE : 0 ≤ E) (hu : 0 ≤ u)
    {Q : ℕ} (hQ : ∀ A ∈ cut s (2*t+1), denom A ≤ Q)
    (hrow : ∀ A ∈ cut s (2*t+1), |livMass w ∅ (d' * denom A) a' m' - T / denom A| ≤
      E * T / denom A + u) :
    |livMass w s d' a' m' - (liv s d a m).card| ≤
      T * ((∑ p ∈ s, (p : ℝ)⁻¹) ^ (2*t+1) / (2*t+1).factorial) +
      E * T * (harmonic Q : ℝ) + (u+1) * Q := by
  obtain ⟨hcard, hsum⟩ := denom_budget hs (fun A hA => (mem_degreeCut.mp hA).1) hQ
  have hT₀ : 0 ≤ T := hT ▸ (by positivity : 0 ≤ (m : ℝ) / d)
  refine (weighted_unit_degree hs hd' hc' hd hc t hw a m hT hrow).trans ?_
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (degree_reciprocal_le ..) hT₀)
    (mul_le_mul_of_nonneg_left hsum (mul_nonneg hE hT₀)))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity))

end
end Erdos970.Research.Brun.Edge
