import Submission.AgentAK_LimInterpolation

/-!
# One unconditional Sidon set at every exponent below `sqrt 2 - 1`

The variable-precision first-moment estimate has already been established.
The present file performs the all-scale interpolation and quantifies every
real exponent below the critical value for the same set.
-/

open Filter MeasureTheory Asymptotics
open scoped ENNReal
open AgentAK

namespace AgentAKLim

theorem limCutoff_strictMono : StrictMono limCutoff := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold limCutoff
  apply Nat.pow_lt_pow_right (by norm_num)
  have hh := precisionExponent_strictMono (show i < i+1 by omega)
  omega

/-- Deterministic all-scale interpolation for the critical schedule. -/
theorem deletedUnion_lim_power
    (raw : ℕ → Finset ℕ) (start p q : ℕ)
    (hgap : (p : ℝ)*(1+Real.sqrt 2) < (q : ℝ))
    (hsid : ∀ i, IsSidon (raw i : Set ℕ))
    (hcat : StageCategories raw)
    (hbound : ∀ i x, x ∈ raw i → 1 ≤ x ∧ x ≤ limCutoff i)
    (hpopulation : ∀ i ≥ start, limPopulation i ≤ (raw i).card)
    (hcollision : ∀ i ≥ start,
      2*(AgentP.conflictPairs raw i).card ≤ (raw i).card) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, N^p ≤ (Set.Icc 1 N ∩ deletedUnion raw).ncard^q := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (lim_endpoint_eventually p q hgap)
  let s := max start k
  let N₀ := limCutoff s
  have hresult := deletion_all_scale_power raw p q N₀ hsid hcat (by
    intro N hN
    obtain ⟨i, hi, hlow, hupp⟩ := exists_completed_stage limCutoff_strictMono s N hN
    have histart : start ≤ i := (le_max_left _ _).trans hi
    have hik : k ≤ i := (le_max_right _ _).trans hi
    refine ⟨i, ?_, hcollision i histart, ?_⟩
    · intro x hx
      have hh := hbound i x hx
      exact ⟨hh.1, hh.2.trans hlow⟩
    · calc
        2^q * N^p ≤ 2^q * (limCutoff (i+1))^p :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hupp) p)
        _ ≤ (limPopulation i)^q := hk i hik
        _ ≤ (raw i).card^q := Nat.pow_le_pow_left (hpopulation i histart) q)
  exact ⟨N₀, hresult.2⟩

/-- Every rational exponent strictly below the critical ratio works for
one good slope with a constant-one eventual all-scale bound. -/
theorem realLog_good_all_rational (α : Slope)
    (hgood : ∀ᶠ i : ℕ in atTop,
      2*(AgentP.conflictPairs (realLogTower α) i).card ≤ (realLogTower α i).card) :
    ∀ p q : ℕ, 0 < q → (p : ℝ)*(1+Real.sqrt 2) < (q : ℝ) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (N : ℝ)^((p : ℝ)/(q : ℝ)) ≤ Erdos39AgentA.counting (realLogDeletedSet α) N := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hgood
  let start := max realLogProofStart k
  intro p q hq hpq
  obtain ⟨N₀,hpower⟩ := deletedUnion_lim_power (realLogTower α) start p q hpq
    (realLogTower_sidon_stages α) (realLogTower_categories α)
    (realLogTower_bound α)
    (by intro i hi; exact realLogProofStart_spec i ((le_max_left _ _).trans hi) α)
    (by intro i hi; exact hk i ((le_max_right _ _).trans hi))
  exact ⟨N₀, AgentAK.rational_power_lower (realLogDeletedSet α) p q N₀ hq hpower⟩

/-- Rational exponents with the needed strict gap are cofinal below
`sqrt 2 - 1`. -/
theorem critical_rational_cofinal (s : ℝ) (hs : s < Real.sqrt 2-1) :
    ∃ p q : ℕ, 0 < q ∧ (p : ℝ)*(1+Real.sqrt 2) < (q : ℝ) ∧
      s ≤ (p : ℝ)/(q : ℝ) := by
  have hcriticalpos : (0 : ℝ) < Real.sqrt 2-1 := by
    have h := Real.one_lt_sqrt_two
    linarith
  have hmax : max s 0 < Real.sqrt 2-1 := max_lt hs hcriticalpos
  obtain ⟨r, hlow, hupp⟩ := exists_rat_btwn hmax
  have hrposR : (0 : ℝ) < (r : ℝ) := lt_of_le_of_lt (le_max_right s 0) hlow
  have hrpos : (0 : ℚ) < r := Rat.cast_pos.mp hrposR
  have hnum : 0 ≤ r.num := le_of_lt (Rat.num_pos.mpr hrpos)
  let p : ℕ := r.num.toNat
  let q : ℕ := r.den
  have hpEq : (p : ℝ) = (r.num : ℝ) := by
    have hh : (p : ℤ) = r.num := Int.toNat_of_nonneg hnum
    exact_mod_cast hh
  have hrEq : (r : ℝ) = (p : ℝ)/(q : ℝ) := by
    rw [Rat.cast_def, hpEq]
  have hq : 0 < q := r.den_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hupp' : (p : ℝ)/(q : ℝ) < Real.sqrt 2-1 := by simpa only [← hrEq] using hupp
  have hmult : (p : ℝ) < (Real.sqrt 2-1)*(q : ℝ) := (div_lt_iff₀ hqR).mp hupp'
  have hgamma : (0 : ℝ) < 1+Real.sqrt 2 := by positivity
  have hmul := mul_lt_mul_of_pos_right hmult hgamma
  have hsqrt : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hcrit : (Real.sqrt 2-1)*(1+Real.sqrt 2) = 1 := by nlinarith only [hsqrt]
  have heq : ((Real.sqrt 2-1)*(q : ℝ))*(1+Real.sqrt 2) = q := by
    calc
      _ = ((Real.sqrt 2-1)*(1+Real.sqrt 2))*(q : ℝ) := by ring
      _ = _ := by rw [hcrit]; ring
  rw [heq] at hmul
  have hs' : s < (p : ℝ)/(q : ℝ) := by
    rw [← hrEq]
    exact lt_of_le_of_lt (le_max_left s 0) hlow
  exact ⟨p,q,hq,hmul,hs'.le⟩

/-- At a good slope, the same set eventually dominates `N^s` with
constant one for *every* real `s < sqrt 2 - 1`. -/
theorem realLog_good_all_below_critical (α : Slope)
    (hgood : ∀ᶠ i : ℕ in atTop,
      2*(AgentP.conflictPairs (realLogTower α) i).card ≤ (realLogTower α i).card) :
    ∀ s : ℝ, s < Real.sqrt 2-1 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (N : ℝ)^s ≤ Erdos39AgentA.counting (realLogDeletedSet α) N := by
  intro s hs
  obtain ⟨p,q,hq,hgap,hsq⟩ := critical_rational_cofinal s hs
  obtain ⟨N₀,hN₀⟩ := realLog_good_all_rational α hgood p q hq hgap
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast ((le_max_right N₀ 1).trans hN)
  exact (Real.rpow_le_rpow_of_exponent_le hN1 hsq).trans (hN₀ N hN0)

/-- Almost every common slope yields one infinite Sidon set simultaneously
working for every exponent below `sqrt 2 - 1`. -/
theorem ae_realLog_all_below_critical :
    ∀ᵐ α ∂slopeMeasure, (realLogDeletedSet α).Infinite ∧
      IsSidon (realLogDeletedSet α) ∧
      ∀ s : ℝ, s < Real.sqrt 2-1 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (N : ℝ)^s ≤ Erdos39AgentA.counting (realLogDeletedSet α) N := by
  filter_upwards [ae_realLog_eventually_small_conflicts] with α hgood
  exact ⟨realLogDeletedSet_infinite α, realLogDeletedSet_sidon α,
    realLog_good_all_below_critical α hgood⟩

/-- Unconditional one-set all-scale theorem, with constant one eventually
for every real exponent strictly below `sqrt 2 - 1`. -/
theorem exists_sidon_eventually_below_critical :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      ∀ s : ℝ, s < Real.sqrt 2-1 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (N : ℝ)^s ≤ (((Set.Icc 1 N) ∩ A).ncard : ℝ) := by
  obtain ⟨α, hα⟩ := ae_realLog_all_below_critical.exists
  exact ⟨realLogDeletedSet α, hα⟩

/-- One unconditional infinite Sidon set satisfies the desired all-scale
bound at exponent `sqrt 2 - 1 - ε`, for every positive real `ε`. -/
theorem exists_sidon_sqrt_two_sub_one_sub_eps :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => (N : ℝ)^(Real.sqrt 2-1-ε)) =O[atTop]
        (fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) := by
  obtain ⟨A, hinf, hsid, hall⟩ := exists_sidon_eventually_below_critical
  refine ⟨A, hinf, hsid, ?_⟩
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := hall (Real.sqrt 2-1-ε) (by linarith)
  apply (Erdos39AgentA.isBigO_counting_iff A _).2
  exact ⟨1, by norm_num, N₀, by simpa [Erdos39AgentA.counting] using hN₀⟩

#print axioms limCutoff_strictMono
#print axioms deletedUnion_lim_power
#print axioms realLog_good_all_rational
#print axioms critical_rational_cofinal
#print axioms realLog_good_all_below_critical
#print axioms ae_realLog_all_below_critical
#print axioms exists_sidon_eventually_below_critical
#print axioms exists_sidon_sqrt_two_sub_one_sub_eps

end AgentAKLim
