import Submission.UnitPoolPowerSaving1057
/-! A necessary abundance condition derived from the conjecture. -/
open Nat Real Filter Set Finset
open scoped Topology BigOperators
namespace Erdos1057UnitPoolRankin

def highWeightCarmichaelSet (X δ c : ℝ) : Set ℕ :=
  {n | IsCarmichael n ∧ (n : ℝ) ≤ X ∧
    c * δ * Real.log X < unitPoolWeight (ArithmeticFunction.carmichael n) δ}

theorem erdos_1057_implies_highWeight_abundance
    (hlimit : type_of% @Erdos1057.erdos_1057) (δ c η : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 ≤ c) (hc1 : c < 1) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop,
      X ^ (1 - η) ≤ ((highWeightCarmichaelSet X δ c).ncard : ℝ) := by
  let gap : ℝ := (1 - c) * δ / 6
  have hgap : 0 < gap := by dsimp [gap]; positivity
  let a : ℝ := min (η / 2) (gap / 2)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have haη : a < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hagap : a < gap := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hlow := (Erdos1057Audit.formal_statement_iff_lower_bound.mp hlimit) a ha
  have hsmall := eventually_lowWeight_power_saving δ c hδ hδ1 hc hc1
  have hpowη : ∀ᶠ X : ℝ in atTop, (2 : ℝ) ≤ X ^ (η - a) :=
    (tendsto_rpow_atTop (by linarith : 0 < η - a)).eventually_ge_atTop 2
  have hpowgap : ∀ᶠ X : ℝ in atTop, (34 : ℝ) ≤ X ^ (gap - a) :=
    (tendsto_rpow_atTop (by linarith : 0 < gap - a)).eventually_ge_atTop 34
  filter_upwards [hlow, hsmall, hpowη, hpowgap, eventually_ge_atTop (1 : ℝ)] with X hlow hsmall hpowη hpowgap hX
  have hXp : 0 < X := by linarith
  have hcover : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ X} ⊆
      lowWeightCarmichaelSet X δ c ∪ highWeightCarmichaelSet X δ c := by
    intro n hn
    by_cases hw : unitPoolWeight (ArithmeticFunction.carmichael n) δ ≤ c * δ * Real.log X
    · exact Or.inl ⟨hn.1, hn.2, hw⟩
    · exact Or.inr ⟨hn.1, hn.2, lt_of_not_ge hw⟩
  have hfinite : (lowWeightCarmichaelSet X δ c ∪ highWeightCarmichaelSet X δ c).Finite := by
    apply (Erdos1057Audit.counting_set_finite X).subset
    intro n hn
    rcases hn with hn | hn
    · exact ⟨hn.1, hn.2.1⟩
    · exact ⟨hn.1, hn.2.1⟩
  have hcard := (Set.ncard_le_ncard hcover hfinite).trans
    (Set.ncard_union_le (lowWeightCarmichaelSet X δ c) (highWeightCarmichaelSet X δ c))
  have hcardR : Erdos1057.carmichaelCounting X ≤
      ((lowWeightCarmichaelSet X δ c).ncard : ℝ) +
      ((highWeightCarmichaelSet X δ c).ncard : ℝ) := by
    unfold Erdos1057.carmichaelCounting
    exact_mod_cast hcard
  have heqη : X ^ (1 - η) * X ^ (η - a) = X ^ (1 - a) := by
    rw [← Real.rpow_add hXp]
    congr 1
    ring
  have heqgap : X ^ (1 - gap) * X ^ (gap - a) = X ^ (1 - a) := by
    rw [← Real.rpow_add hXp]
    congr 1
    ring
  have hηle : 2 * X ^ (1 - η) ≤ X ^ (1 - a) := by
    have h := mul_le_mul_of_nonneg_left hpowη (Real.rpow_nonneg hXp.le (1 - η))
    rw [heqη] at h
    nlinarith
  have hgaple : 34 * X ^ (1 - gap) ≤ X ^ (1 - a) := by
    have h := mul_le_mul_of_nonneg_left hpowgap (Real.rpow_nonneg hXp.le (1 - gap))
    rw [heqgap] at h
    nlinarith
  dsimp [gap] at hgaple
  linarith
#print axioms erdos_1057_implies_highWeight_abundance
end Erdos1057UnitPoolRankin
