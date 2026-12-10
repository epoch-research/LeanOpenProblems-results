import Submission.TagBudgets

/-! Consolidated numerical hypotheses for a call to the finite refinement lemmas. -/
namespace Erdos138.Tag.Scale
open Real Filter

/-- All three union bounds for one choice of reciprocal edit rates and cutoffs.
`c₁, c₂` give the flip thresholds `k / c₁`, `k / c₂`. -/
structure Ready (D q t R R0 : ℕ) (c₁ c₂ : ℝ) : Prop where
  coarse : ∀ nW : ℕ, nW ≤ (kLen t + grid t + 2)^(q*nDim t) →
    (nW:ℝ) * shortLen t * 2 * exp (-(cutoff t:ℝ)/16) < 1
  modular : ∀ (nT nE : ℕ), nT ≤ tagBound t → nE ≤ (size D t)^2 →
    (nT:ℝ)*((kLen t:ℝ)+1)*2*(maxPrime t:ℝ)^3 * exp (-(shortLen t:ℝ)/(8*R)) +
      nE*(2:ℝ)^(kLen t)/(R:ℝ)^(((kLen t:ℝ)/c₁)/2) < 1
  integer : ∀ (nT nE : ℕ), nT ≤ tagBound t → nE ≤ (size D t)^2 →
    (nT:ℝ)*2*(4*(cap D t:ℝ)+1)^3 * exp (-(hugeLen t:ℝ)/(8*R0)) +
      nE*(2:ℝ)^(kLen t)/(R0:ℝ)^(((kLen t:ℝ)/c₂)/2) < 1

/-- Select fixed rare-edit rates after fixing the desired base `2^D`. This form allows the
final threshold denominator to depend on the reciprocal rate used in the preceding pass. -/
theorem choose_budgets (D q : ℕ) (c₁ : ℝ) (hc₁ : 0<c₁) (c₂ : ℕ → ℝ)
    (hc₂ : ∀ R, 2 ≤ R → 0<c₂ R) :
    ∃ R R0 : ℕ, 2 ≤ R ∧ 2 ≤ R0 ∧ ∀ᶠ t : ℕ in atTop, Ready D q t R R0 c₁ (c₂ R) := by
  obtain ⟨R,hR,hRglob⟩ := exists_sparse_rate D (γ:=1/(2*c₁)) (K:=1/4) (by positivity) (by norm_num)
  have hc₂' := hc₂ R hR
  obtain ⟨R0,hR0,hR0glob⟩ := exists_sparse_rate D (γ:=1/(2*(c₂ R))) (K:=1/4) (by positivity) (by norm_num)
  refine ⟨R,R0,hR,hR0,?_⟩
  filter_upwards [eventually_guard_budget q (c:=1/16) (K:=1) (by norm_num) (by norm_num),
    eventually_mod_budget R (by omega) (K:=1/4) (by norm_num),
    eventually_true_budget D R0 (by omega) (K:=1/4) (by norm_num),hRglob,hR0glob] with t hcoarse hm ht hr hr0
  constructor
  · intro nW hW
    have hW' : (nW:ℝ) ≤ (wordBound q t:ℝ) := by exact_mod_cast (by simpa only [wordBound, pow_mul] using hW : nW ≤ wordBound q t)
    rw [show -(cutoff t:ℝ)/16 = -(1/16)*(cutoff t:ℝ) by ring]
    apply lt_of_le_of_lt ?_ hcoarse
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc (nW:ℝ)*(shortLen t:ℝ)*2 ≤ 2*(wordBound q t:ℝ)*((shortLen t:ℝ)+1) := by
          rw [mul_comm _ (2:ℝ),mul_assoc]; gcongr; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (kLen t)])
  · intro nT nE hT hE
    have ht' : (nT:ℝ) ≤ tagBound t := by exact_mod_cast hT
    have he' : (nE:ℝ) ≤ (size D t:ℝ)^2 := by exact_mod_cast hE
    have hglob : (nE:ℝ)*(2:ℝ)^(kLen t)/(R:ℝ)^(((kLen t:ℝ)/c₁)/2) < 1/4 := by
      rw [show ((kLen t:ℝ)/c₁)/2 = 1/(2*c₁)*(kLen t:ℝ) by ring]
      apply lt_of_le_of_lt ?_ hr
      gcongr; exact he'.trans ((by nlinarith [sq_nonneg (size D t:ℝ)]):_)
    have hloc : (nT:ℝ)*((kLen t:ℝ)+1)*2*(maxPrime t:ℝ)^3*exp (-(shortLen t:ℝ)/(8*R)) < 1/4 := by
      apply lt_of_le_of_lt ?_ hm; gcongr
    linarith only [hloc,hglob]
  · intro nT nE hT hE
    have ht' : (nT:ℝ) ≤ tagBound t := by exact_mod_cast hT
    have he' : (nE:ℝ) ≤ (size D t:ℝ)^2 := by exact_mod_cast hE
    have hglob : (nE:ℝ)*(2:ℝ)^(kLen t)/(R0:ℝ)^(((kLen t:ℝ)/(c₂ R))/2) < 1/4 := by
      rw [show ((kLen t:ℝ)/(c₂ R))/2 = 1/(2*(c₂ R))*(kLen t:ℝ) by ring]
      apply lt_of_le_of_lt ?_ hr0
      gcongr; exact he'.trans ((by nlinarith [sq_nonneg (size D t:ℝ)]):_)
    have hloc : (nT:ℝ)*2*(4*(cap D t:ℝ)+1)^3*exp (-(hugeLen t:ℝ)/(8*R0)) < 1/4 := by
      apply lt_of_le_of_lt ?_ ht
      have h : (nT:ℝ) ≤ (tagBound t:ℝ)*((kLen t:ℝ)+1) := ht'.trans (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (kLen t)]))
      gcongr
    linarith only [hloc,hglob]

end Erdos138.Tag.Scale
