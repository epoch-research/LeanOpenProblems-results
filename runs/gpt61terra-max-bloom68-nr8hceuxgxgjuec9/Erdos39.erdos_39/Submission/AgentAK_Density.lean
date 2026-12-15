import Submission.AgentAK_Main

/-!
# The same witness works for every exponent below `2/5`

The precision `2^(5 i²)` and prime ceiling `2^(2 i²)` have limiting
ratio `2/5`.  The good-slope property proved in `AgentAK_Main` is independent
of the requested exponent, so a single Sidon set works simultaneously for
all smaller exponents.
-/

open Filter MeasureTheory Asymptotics

namespace AgentAK

/-- A deliberately generous index threshold for comparing stage endpoints. -/
def rationalPowerThreshold (p q : ℕ) : ℕ := 2*q + 19*p + 1

/-- Integer endpoint comparison for any rational exponent `p/q < 2/5`. -/
theorem sub_twoFifths_endpoint (p q i : ℕ) (hgap : 5*p < 2*q)
    (hi : rationalPowerThreshold p q ≤ i) :
    2^q * (threeEighthsCutoff (i+1))^p ≤ (threeEighthsPopulation i)^q := by
  have hgap' : 5*p+1 ≤ 2*q := by omega
  have hgmul := Nat.mul_le_mul_right (i^2) hgap'
  have hi' : 2*q+19*p+1 ≤ i := hi
  have hi1 : 1 ≤ i := by omega
  have himul := Nat.mul_le_mul_right i hi'
  have hrem := Nat.mul_le_mul_right (q+7*p) hi1
  have hisq : i ≤ 2*i^2 := by nlinarith
  have hsub : 2*i^2-i+i = 2*i^2 := Nat.sub_add_cancel hisq
  unfold threeEighthsCutoff threeEighthsPopulation
  rw [← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  nlinarith

/-- Deterministic all-scale interpolation at every rational exponent below
`2/5`, for any raw tower meeting the displayed stage hypotheses. -/
theorem deletedUnion_sub_twoFifths_power
    (raw : ℕ → Finset ℕ) (start p q : ℕ) (hgap : 5*p < 2*q)
    (hsid : ∀ i, IsSidon (raw i : Set ℕ))
    (hcat : StageCategories raw)
    (hbound : ∀ i x, x ∈ raw i → 1 ≤ x ∧ x ≤ threeEighthsCutoff i)
    (hpopulation : ∀ i ≥ start, threeEighthsPopulation i ≤ (raw i).card)
    (hcollision : ∀ i ≥ start,
      2 * (AgentP.conflictPairs raw i).card ≤ (raw i).card) :
    ∀ N ≥ threeEighthsCutoff (max start (rationalPowerThreshold p q)),
      N^p ≤ (Set.Icc 1 N ∩ deletedUnion raw).ncard^q := by
  let N₀ := threeEighthsCutoff (max start (rationalPowerThreshold p q))
  have hresult := deletion_all_scale_power raw p q N₀ hsid hcat (by
    intro N hN
    obtain ⟨i, hi, hlow, hupp⟩ := exists_completed_stage threeEighthsCutoff_strictMono
      (max start (rationalPowerThreshold p q)) N hN
    have histart : start ≤ i := (le_max_left _ _).trans hi
    have hithresh : rationalPowerThreshold p q ≤ i := (le_max_right _ _).trans hi
    refine ⟨i, ?_, hcollision i histart, ?_⟩
    · intro x hx
      have hh := hbound i x hx
      exact ⟨hh.1, hh.2.trans hlow⟩
    · calc
        2^q * N^p ≤ 2^q * (threeEighthsCutoff (i+1))^p :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hupp) p)
        _ ≤ (threeEighthsPopulation i)^q := sub_twoFifths_endpoint p q i hgap hithresh
        _ ≤ (raw i).card^q := Nat.pow_le_pow_left (hpopulation i histart) q)
  exact hresult.2

/-- Convert a natural-power inequality to the corresponding real-power
lower bound (in fact with constant one). -/
theorem rational_power_lower (A : Set ℕ) (p q N₀ : ℕ) (hq : 0 < q)
    (h : ∀ N ≥ N₀, N^p ≤ (Set.Icc 1 N ∩ A).ncard^q) :
    ∀ N ≥ N₀, (N : ℝ)^((p : ℝ)/(q : ℝ)) ≤ Erdos39AgentA.counting A N := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqR
  intro N hN
  have hcast : (N : ℝ)^p ≤ Erdos39AgentA.counting A N ^ q := by
    change (N : ℝ)^p ≤ (((Set.Icc 1 N ∩ A).ncard : ℝ)^q)
    exact_mod_cast h N hN
  have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (N : ℝ)^p) hcast
    (by positivity : (0 : ℝ) ≤ 1/(q : ℝ))
  have hleft : ((N : ℝ)^p)^((1 : ℝ)/(q : ℝ)) =
      (N : ℝ)^((p : ℝ)/(q : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1
    ring
  have hright : (Erdos39AgentA.counting A N ^ q)^((1 : ℝ)/(q : ℝ)) =
      Erdos39AgentA.counting A N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Erdos39AgentA.counting_nonneg _ _)]
    have hh : (q : ℝ) * (1/(q : ℝ)) = 1 := by field_simp
    rw [hh, Real.rpow_one]
  rw [hleft, hright] at hp
  exact hp

/-- One good slope yields all rational sub-`2/5` exponents, with no further
countable intersection or additional probabilistic assumptions. -/
theorem realLog_good_all_rational (α : Slope)
    (hgood : ∀ᶠ i : ℕ in atTop,
      2 * (AgentP.conflictPairs (realLogTower α) i).card ≤ (realLogTower α i).card) :
    ∀ p q : ℕ, 5*p < 2*q →
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (N : ℝ)^((p : ℝ)/(q : ℝ)) ≤ Erdos39AgentA.counting (realLogDeletedSet α) N := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hgood
  let start := max realLogProofStart k
  intro p q hpq
  have hq : 0 < q := by omega
  let N₀ := threeEighthsCutoff (max start (rationalPowerThreshold p q))
  have hpower := deletedUnion_sub_twoFifths_power (realLogTower α) start p q hpq
    (realLogTower_sidon_stages α) (realLogTower_categories α)
    (realLogTower_bound α)
    (by intro i hi; exact realLogProofStart_spec i ((le_max_left _ _).trans hi) α)
    (by intro i hi; exact hk i ((le_max_right _ _).trans hi))
  exact ⟨N₀, rational_power_lower (realLogDeletedSet α) p q N₀ hq hpower⟩

/-- Rational exponents allowed by the integer endpoint criterion are
cofinal below `2/5`. -/
theorem sub_twoFifths_rational_cofinal (s : ℝ) (hs : s < (2 : ℝ)/5) :
    ∃ p q : ℕ, 5*p < 2*q ∧ s ≤ (p : ℝ)/(q : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
  let m : ℕ := k+1
  let p : ℕ := 2*m
  let q : ℕ := 5*m+1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hqpos : (0 : ℝ) < 5*(m : ℝ)+1 := by positivity
  have hk' : (1 : ℝ)/(m : ℝ) < (2 : ℝ)/5-s := by simpa [m] using hk
  have heq : (2 : ℝ)/5 - 2*(m : ℝ)/(5*(m : ℝ)+1) =
      (2 : ℝ)/(5*(5*(m : ℝ)+1)) := by
    field_simp
    ring
  have hratio : (2 : ℝ)/5 - 2*(m : ℝ)/(5*(m : ℝ)+1) ≤ 1/(m : ℝ) := by
    rw [heq]
    apply (div_le_div_iff₀ (by positivity) hmpos).2
    nlinarith
  have hlt : s < 2*(m : ℝ)/(5*(m : ℝ)+1) := by linarith
  refine ⟨p, q, ?_, ?_⟩
  · dsimp [p, q]
    omega
  · simpa only [p, q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hlt.le

/-- For a good slope, the very same set eventually dominates `N^s` with
constant one, simultaneously for every real `s < 2/5`. -/
theorem realLog_good_all_sub_twoFifths (α : Slope)
    (hgood : ∀ᶠ i : ℕ in atTop,
      2 * (AgentP.conflictPairs (realLogTower α) i).card ≤ (realLogTower α i).card) :
    ∀ s : ℝ, s < (2 : ℝ)/5 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (N : ℝ)^s ≤ Erdos39AgentA.counting (realLogDeletedSet α) N := by
  intro s hs
  obtain ⟨p,q,hgap,hsq⟩ := sub_twoFifths_rational_cofinal s hs
  obtain ⟨N₀,hN₀⟩ := realLog_good_all_rational α hgood p q hgap
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast ((le_max_right N₀ 1).trans hN)
  exact (Real.rpow_le_rpow_of_exponent_le hN1 hsq).trans (hN₀ N hN0)

/-- Almost every admissible slope produces a single infinite Sidon set with
the constant-one all-scale lower bound for every exponent below `2/5`. -/
theorem ae_realLog_sub_twoFifths :
    ∀ᵐ α ∂slopeMeasure, (realLogDeletedSet α).Infinite ∧
      IsSidon (realLogDeletedSet α) ∧
      ∀ s : ℝ, s < (2 : ℝ)/5 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (N : ℝ)^s ≤ Erdos39AgentA.counting (realLogDeletedSet α) N := by
  filter_upwards [ae_realLog_eventually_small_conflicts] with α hgood
  exact ⟨realLogDeletedSet_infinite α, realLogDeletedSet_sidon α,
    realLog_good_all_sub_twoFifths α hgood⟩

/-- Unconditional one-set all-scale theorem, with an eventually constant
one bound for every real exponent below `2/5`. -/
theorem exists_sidon_eventually_sub_twoFifths :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      ∀ s : ℝ, s < (2 : ℝ)/5 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (N : ℝ)^s ≤ (((Set.Icc 1 N) ∩ A).ncard : ℝ) := by
  obtain ⟨α, hα⟩ := ae_realLog_sub_twoFifths.exists
  exact ⟨realLogDeletedSet α, hα⟩

/-- In the original Big-O counting notation, a *single* unconditional
infinite Sidon set has density exponent `2/5 - ε` at every sufficiently
large scale, for every positive real `ε`. -/
theorem exists_sidon_all_twoFifths_sub_eps :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => (N : ℝ)^((2 : ℝ)/5-ε)) =O[atTop]
        (fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) := by
  obtain ⟨A, hinf, hsid, hall⟩ := exists_sidon_eventually_sub_twoFifths
  refine ⟨A, hinf, hsid, ?_⟩
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := hall ((2 : ℝ)/5-ε) (by linarith)
  apply (Erdos39AgentA.isBigO_counting_iff A _).2
  exact ⟨1, by norm_num, N₀, by simpa [Erdos39AgentA.counting] using hN₀⟩

#print axioms sub_twoFifths_endpoint
#print axioms deletedUnion_sub_twoFifths_power
#print axioms rational_power_lower
#print axioms realLog_good_all_rational
#print axioms sub_twoFifths_rational_cofinal
#print axioms realLog_good_all_sub_twoFifths
#print axioms ae_realLog_sub_twoFifths
#print axioms exists_sidon_eventually_sub_twoFifths
#print axioms exists_sidon_all_twoFifths_sub_eps

end AgentAK
