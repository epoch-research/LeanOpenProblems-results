import Submission.UnitPoolRankin1057
import Submission.SmoothShiftNecessary1057

/-! A fixed-power saving for the small unit-pool-weight subclass. -/
open Nat Real Filter Set Finset Asymptotics
open scoped Topology BigOperators Asymptotics

namespace Erdos1057UnitPoolRankin
open Erdos1057LambdaAsymptotic

theorem eventually_lowWeight_power_saving (δ c : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 ≤ c) (hc1 : c < 1) :
    ∀ᶠ X : ℝ in atTop,
      ((lowWeightCarmichaelSet X δ c).ncard : ℝ) ≤
        17 * X ^ (1 - (1 - c) * δ / 6) := by
  let d : ℝ := (1 - c) * δ
  have hd : 0 < d := mul_pos (by linarith) hδ
  have hd1 : d ≤ 1 := by dsimp [d]; nlinarith
  have hsmall : ∀ᶠ X : ℝ in atTop, Real.log X ≤ X ^ (d / 6) := by
    filter_upwards [(isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < d / 6)).def
        (by norm_num : (0 : ℝ) < 1), eventually_ge_atTop (1 : ℝ)] with X h hx
    have hh := (le_abs_self (Real.log X)).trans h
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ X) _)] using hh
  have hY : ∀ᶠ X : ℝ in atTop, 4 ≤ X ^ (2 * d / 3) :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 2 * d / 3)).eventually_ge_atTop 4
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, hsmall, hY] with X hX hlog hsmallX hY4
  have hXp : 0 < X := by linarith
  let Y : ℝ := X ^ (2 * d / 3)
  have hY4' : 4 ≤ Y := hY4
  obtain ⟨k, hk, hXk, hkupper⟩ := exists_cube_cutoff X hX
  obtain ⟨m, hm, hmY, hmlower⟩ := exists_sqrt_cutoff Y hY4'
  have hbound := lowWeightCarmichaelSet_ncard_le X Y δ c k m hXp (by linarith) hδ1 hk hm hXk hmY
  have hlow : Y * X ^ (1 - (1 - c) * δ) ≤ X ^ (1 - d / 6) := by
    have heq : Y * X ^ (1 - (1 - c) * δ) = X ^ (1 - d / 3) := by
      dsimp [Y]
      rw [← Real.rpow_add hXp]
      congr 1
      dsimp [d]
      ring_nf
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hcube : 2 * (k : ℝ) ^ 2 ≤ 8 * X ^ (1 - d / 6) := by
    have hcub := cube_cutoff_square_le X k hX hkupper
    have hp : X ^ (2 / 3 : ℝ) ≤ X ^ (1 - d / 6) :=
      Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    nlinarith
  have hsqrt : Real.sqrt Y = X ^ (d / 3) := by
    dsimp [Y]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]
    congr 1
    ring_nf
  have hcrt : X / (m : ℝ) * (1 + Real.log ((k : ℝ) ^ 2)) ≤
      8 * X ^ (1 - d / 6) := by
    calc
      _ ≤ 8 * X * Real.log X / Real.sqrt Y :=
        crt_harmonic_term_le X Y k m hX hlog hY4' hk hkupper hm hmlower
      _ = 8 * Real.log X * X ^ (1 - d / 3) := by
        rw [hsqrt, Real.rpow_sub hXp, Real.rpow_one]
        ring_nf
      _ ≤ 8 * X ^ (d / 6) * X ^ (1 - d / 3) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hXp.le _)
        nlinarith
      _ = 8 * X ^ (1 - d / 6) := by
        rw [mul_assoc, ← Real.rpow_add hXp]
        congr 1
        ring_nf
  dsimp [d] at hlow hcube hcrt
  nlinarith

/-- An eventual uniform small-weight bound on actual Carmichael exponents
would refute the conjecture. The hypothesis is not established here. -/
theorem eventual_uniform_lowWeight_refutes_spec (δ c : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 ≤ c) (hc1 : c < 1)
    (hW : ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, IsCarmichael n → (n : ℝ) ≤ X →
      unitPoolWeight (ArithmeticFunction.carmichael n) δ ≤ c * δ * Real.log X) :
    ¬ (type_of% @Erdos1057.erdos_1057) := by
  have hgap : 0 < (1 - c) * δ / 6 := by positivity
  apply Erdos1057SmoothNecessary.fixed_power_saving_refutes_spec
    (h := (1 - c) * δ / 6) (K := 17) hgap
  filter_upwards [eventually_lowWeight_power_saving δ c hδ hδ1 hc hc1, hW] with X hsave hW
  have hsub : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ X} ⊆
      lowWeightCarmichaelSet X δ c := by
    intro n hn
    exact ⟨hn.1, hn.2, hW n hn.1 hn.2⟩
  have hfinite : (lowWeightCarmichaelSet X δ c).Finite := by
    apply (Erdos1057Audit.counting_set_finite X).subset
    intro n hn
    exact ⟨hn.1, hn.2.1⟩
  have hcard := Set.ncard_le_ncard hsub hfinite
  have hcardR : Erdos1057.carmichaelCounting X ≤
      ((lowWeightCarmichaelSet X δ c).ncard : ℝ) := by
    unfold Erdos1057.carmichaelCounting
    exact_mod_cast hcard
  exact hcardR.trans hsave

/-- If the conjecture held, every fixed admissible pair of parameters would
have arbitrarily large scales containing a Carmichael number with large unit
pool weight. This is a necessary condition, not a proof of the conjecture. -/
theorem erdos_1057_implies_unbounded_large_unitPoolWeight
    (hlimit : type_of% @Erdos1057.erdos_1057) (δ c : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 ≤ c) (hc1 : c < 1) :
    ∀ X₀ : ℝ, ∃ X : ℝ, X₀ ≤ X ∧ ∃ n : ℕ, IsCarmichael n ∧ (n : ℝ) ≤ X ∧
      c * δ * Real.log X < unitPoolWeight (ArithmeticFunction.carmichael n) δ := by
  intro X₀
  by_contra hnone
  have hW : ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, IsCarmichael n → (n : ℝ) ≤ X →
      unitPoolWeight (ArithmeticFunction.carmichael n) δ ≤ c * δ * Real.log X := by
    apply Filter.eventually_atTop.mpr
    refine ⟨X₀, ?_⟩
    intro X hX n hn hnX
    by_contra hnot
    exact hnone ⟨X, hX, n, hn, hnX, lt_of_not_ge hnot⟩
  exact (eventual_uniform_lowWeight_refutes_spec δ c hδ hδ1 hc hc1 hW) hlimit

#print axioms erdos_1057_implies_unbounded_large_unitPoolWeight
#print axioms eventual_uniform_lowWeight_refutes_spec
#print axioms eventually_lowWeight_power_saving
end Erdos1057UnitPoolRankin
