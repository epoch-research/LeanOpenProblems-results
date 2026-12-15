import Submission.UnitPoolAbundance1057
/-! Fixed-cutoff high-λ power saving and a necessary low-λ high-weight consequence. -/
open Nat Real Filter Set Finset Asymptotics
open scoped Topology BigOperators Asymptotics
namespace Erdos1057LambdaAsymptotic

theorem eventually_highLambda_power_saving (a : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) :
    ∀ᶠ X : ℝ in atTop,
      ((highLambdaSet X (X ^ a)).ncard : ℝ) ≤ 16 * X ^ (1 - a / 4) := by
  have hsmall : ∀ᶠ X : ℝ in atTop, Real.log X ≤ X ^ (a / 4) := by
    filter_upwards [(isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < a / 4)).def
        (by norm_num : (0 : ℝ) < 1), eventually_ge_atTop (1 : ℝ)] with X h hx
    have hh := (le_abs_self (Real.log X)).trans h
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ X) _)] using hh
  have hY : ∀ᶠ X : ℝ in atTop, 4 ≤ X ^ a :=
    (tendsto_rpow_atTop ha).eventually_ge_atTop 4
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, hsmall, hY] with X hX hlog hsmallX hY4
  have hXp : 0 < X := by linarith
  let Y : ℝ := X ^ a
  have hY4' : 4 ≤ Y := hY4
  obtain ⟨k, hk, hXk, hkupper⟩ := exists_cube_cutoff X hX
  obtain ⟨m, hm, hmY, hmlower⟩ := exists_sqrt_cutoff Y hY4'
  have hbound := highLambdaSet_ncard_le X Y k m (by linarith) hk hm hXk hmY
  have hcube : 2 * (k : ℝ) ^ 2 ≤ 8 * X ^ (1 - a / 4) := by
    have hcub := cube_cutoff_square_le X k hX hkupper
    have hp : X ^ (2 / 3 : ℝ) ≤ X ^ (1 - a / 4) :=
      Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    linarith
  have hsqrt : Real.sqrt Y = X ^ (a / 2) := by
    dsimp [Y]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]
    congr 1
    ring_nf
  have hcrt : X / (m : ℝ) * (1 + Real.log ((k : ℝ) ^ 2)) ≤
      8 * X ^ (1 - a / 4) := by
    calc
      _ ≤ 8 * X * Real.log X / Real.sqrt Y :=
        crt_harmonic_term_le X Y k m hX hlog hY4' hk hkupper hm hmlower
      _ = 8 * Real.log X * X ^ (1 - a / 2) := by
        rw [hsqrt, Real.rpow_sub hXp, Real.rpow_one]
        ring_nf
      _ ≤ 8 * X ^ (a / 4) * X ^ (1 - a / 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hXp.le _)
        linarith
      _ = 8 * X ^ (1 - a / 4) := by
        rw [mul_assoc, ← Real.rpow_add hXp]
        congr 1
        ring_nf
  change ((highLambdaSet X Y).ncard : ℝ) ≤ _
  linarith

#print axioms eventually_highLambda_power_saving
end Erdos1057LambdaAsymptotic

namespace Erdos1057UnitPoolRankin
open Erdos1057LambdaAsymptotic

def smallLambdaHighWeightSet (X a δ c : ℝ) : Set ℕ :=
  {n | IsCarmichael n ∧ (n : ℝ) ≤ X ∧
    c * δ * Real.log X < unitPoolWeight (ArithmeticFunction.carmichael n) δ ∧
    (ArithmeticFunction.carmichael n : ℝ) < X ^ a}

theorem erdos_1057_implies_smallLambda_highWeight_abundance
    (hlimit : type_of% @Erdos1057.erdos_1057) (a δ c η : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, X ^ (1 - η) ≤
      ((smallLambdaHighWeightSet X a δ c).ncard : ℝ) := by
  let b : ℝ := min (η / 2) (a / 8)
  have hb : 0 < b := lt_min (by linarith) (by linarith)
  have hbη : b < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hba : b < a / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have habund := erdos_1057_implies_highWeight_abundance hlimit δ c b hδ hδ1 hc hc1 hb
  have hlarge := eventually_highLambda_power_saving a ha ha1
  have hpowη : ∀ᶠ X : ℝ in atTop, (2 : ℝ) ≤ X ^ (η - b) :=
    (tendsto_rpow_atTop (by linarith : 0 < η - b)).eventually_ge_atTop 2
  have hpowa : ∀ᶠ X : ℝ in atTop, (32 : ℝ) ≤ X ^ (a / 4 - b) :=
    (tendsto_rpow_atTop (by linarith : 0 < a / 4 - b)).eventually_ge_atTop 32
  filter_upwards [habund, hlarge, hpowη, hpowa, eventually_ge_atTop (1 : ℝ)] with X habund hlarge hpowη hpowa hX
  have hXp : 0 < X := by linarith
  have hcover : highWeightCarmichaelSet X δ c ⊆
      highLambdaSet X (X ^ a) ∪ smallLambdaHighWeightSet X a δ c := by
    intro n hn
    by_cases h : X ^ a ≤ (ArithmeticFunction.carmichael n : ℝ)
    · exact Or.inl ⟨hn.1, hn.2.1, h⟩
    · exact Or.inr ⟨hn.1, hn.2.1, hn.2.2, lt_of_not_ge h⟩
  have hfinite : (highLambdaSet X (X ^ a) ∪ smallLambdaHighWeightSet X a δ c).Finite := by
    apply (Erdos1057Audit.counting_set_finite X).subset
    intro n hn
    rcases hn with hn | hn
    · exact ⟨hn.1, hn.2.1⟩
    · exact ⟨hn.1, hn.2.1⟩
  have hcard := (Set.ncard_le_ncard hcover hfinite).trans
    (Set.ncard_union_le (highLambdaSet X (X ^ a)) (smallLambdaHighWeightSet X a δ c))
  have hcardR : ((highWeightCarmichaelSet X δ c).ncard : ℝ) ≤
      ((highLambdaSet X (X ^ a)).ncard : ℝ) +
      ((smallLambdaHighWeightSet X a δ c).ncard : ℝ) := by
    exact_mod_cast hcard
  have heqη : X ^ (1 - η) * X ^ (η - b) = X ^ (1 - b) := by
    rw [← Real.rpow_add hXp]
    congr 1
    ring
  have heqa : X ^ (1 - a / 4) * X ^ (a / 4 - b) = X ^ (1 - b) := by
    rw [← Real.rpow_add hXp]
    congr 1
    ring
  have hηle : 2 * X ^ (1 - η) ≤ X ^ (1 - b) := by
    have h := mul_le_mul_of_nonneg_left hpowη (Real.rpow_nonneg hXp.le (1 - η))
    rw [heqη] at h
    nlinarith
  have hale : 32 * X ^ (1 - a / 4) ≤ X ^ (1 - b) := by
    have h := mul_le_mul_of_nonneg_left hpowa (Real.rpow_nonneg hXp.le (1 - a / 4))
    rw [heqa] at h
    nlinarith
  linarith

#print axioms erdos_1057_implies_smallLambda_highWeight_abundance
end Erdos1057UnitPoolRankin

namespace Erdos1057UnitPoolRankin
/-- A fixed-power saving for the remaining small-exponent, high-weight core
would disprove the conjecture. The saving is a hypothesis, not established. -/
theorem smallLambdaHighWeight_power_saving_refutes_spec (a δ c ε K : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hε : 0 < ε)
    (hsave : ∀ᶠ X : ℝ in atTop,
      ((smallLambdaHighWeightSet X a δ c).ncard : ℝ) ≤ K * X ^ (1 - ε)) :
    ¬ (type_of% @Erdos1057.erdos_1057) := by
  intro hlimit
  have habund := erdos_1057_implies_smallLambda_highWeight_abundance hlimit a δ c (ε / 2)
    ha ha1 hδ hδ1 hc hc1 (by linarith)
  have hgrow : ∀ᶠ X : ℝ in atTop, K < X ^ (ε / 2) :=
    (tendsto_rpow_atTop (by linarith : 0 < ε / 2)).eventually_gt_atTop K
  have hbad : ∀ᶠ X : ℝ in atTop, False := by
    filter_upwards [habund, hsave, hgrow, eventually_ge_atTop (1 : ℝ)] with X habund hsave hgrow hX
    have hXp : 0 < X := by linarith
    have hmul := mul_lt_mul_of_pos_left hgrow (Real.rpow_pos_of_pos hXp (1 - ε))
    have heq : X ^ (1 - ε) * X ^ (ε / 2) = X ^ (1 - ε / 2) := by
      rw [← Real.rpow_add hXp]
      congr 1
      ring
    rw [heq] at hmul
    nlinarith
  rcases (Filter.Eventually.exists hbad) with ⟨_, h⟩
  exact h
#print axioms smallLambdaHighWeight_power_saving_refutes_spec
end Erdos1057UnitPoolRankin
