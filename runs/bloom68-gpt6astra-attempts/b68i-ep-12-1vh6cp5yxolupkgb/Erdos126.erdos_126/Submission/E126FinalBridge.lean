import Submission.Erdos126Reduction

/-! A fixed polynomial cardinality bound implies the ratio limit via exponential domination. -/
namespace E126Architecture
open Filter Erdos126Investigation Erdos126Reduction

lemma pow_le_constant_mul_exp (d : ℕ) (ε x : ℝ) (hε : 0 < ε) (hx : 0 ≤ x) :
    x^d ≤ ((d.factorial : ℝ) / ε^d) * Real.exp (ε*x) := by
  have hfact : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have h := Real.pow_div_factorial_le_exp (ε*x) (mul_nonneg hε.le hx) d
  have h' := (div_le_iff₀ hfact).mp h
  rw [mul_pow] at h'
  calc
    x^d = (ε^d * x^d) / ε^d := by field_simp
    _ ≤ (Real.exp (ε*x) * (d.factorial : ℝ)) / ε^d :=
      div_le_div_of_nonneg_right h' (pow_nonneg hε.le _)
    _ = _ := by ring

/-- Any one fixed natural polynomial bound suffices, allowing count=0 and vertex 0. -/
theorem ratio_of_nat_polynomial_count (C d : ℕ) (hC : 0 < C)
    (hbound : ∀ A : Finset ℕ, A.card ≤ C * (countPrimes A + 1)^d)
    {f : ℕ → ℕ} (hf : IsMaximal f) :
    Tendsto (fun n ↦ (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  apply (ratio_tendsto_iff_uniform_subexponential hf).mpr
  intro ε hε
  let D : ℝ := (C : ℝ) * ((d.factorial : ℝ) / ε^d) * Real.exp ε
  have hCreal : (0 : ℝ) < C := by exact_mod_cast hC
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, fun A ↦ ?_⟩
  have hA : (A.card : ℝ) ≤ (C : ℝ) * ((countPrimes A : ℝ) + 1)^d := by
    exact_mod_cast hbound A
  have hpow := pow_le_constant_mul_exp d ε ((countPrimes A : ℝ) + 1) hε (by positivity)
  calc
    (A.card : ℝ) ≤ (C : ℝ) * ((countPrimes A : ℝ) + 1)^d := hA
    _ ≤ (C : ℝ) * (((d.factorial : ℝ) / ε^d) * Real.exp (ε * ((countPrimes A : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hpow hCreal.le
    _ = D * Real.exp (ε * (countPrimes A : ℝ)) := by
      rw [mul_add, mul_one, Real.exp_add]
      dsimp [D]
      ring

end E126Architecture
