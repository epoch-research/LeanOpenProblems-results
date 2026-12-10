import Submission.OptimalPrimePair
import Submission.RoughPrimeCover
import Submission.FixedExponent

/-!
# Optimized finite sieve certificates for totient multiplicity

This combines the actual prime-pair upper sieve with the rough-prime cover.
The resulting certificate is a finite real inequality. Its positivity at
unbounded scales is not assumed as an axiom or asserted unconditionally.
-/

set_option autoImplicit false

namespace Erdos821.SievePool

open Finset PrimePairCertificate RoughPrimeCover

/-- The optimized pair bound with its exact, finite error majorant. -/
noncomputable def optimalPairBound (a N z : ℕ) : ℝ :=
  (z : ℝ) + (N : ℝ) / OptimalPrimePair.G a z +
    errorForm a (OptimalPrimePair.D z) (OptimalPrimePair.optimalWeights a z)

/-- The total majorant over even cofactors; `X/a` is natural division. -/
noncomputable def optimalSum (X A : ℕ) (z : ℕ → ℕ) : ℝ :=
  ∑ a ∈ (Icc 1 A).filter Even, optimalPairBound a (X / a) (z a)

/-- Every summand majorizes the actual prime-pair count. -/
theorem pair_le_optimalPairBound (A a N : ℕ) (z : ℕ → ℕ)
    (ha : a ∈ (Icc 1 A).filter Even) (hz : 2 ≤ z a) :
    (primePairCount a N : ℝ) ≤ optimalPairBound a N (z a) := by
  obtain ⟨haI, heven⟩ := mem_filter.mp ha
  have hapos : 1 ≤ a := (mem_Icc.mp haI).1
  have ha1 : a ≠ 1 := fun h => Nat.not_even_one (h ▸ heven)
  exact OptimalPrimePair.primePairCount_le_optimal a N (z a) heven (by omega) hz

/-- An unconditional finite smooth-prime lower bound, which may be negative. -/
theorem smooth_card_lower (X y A : ℕ) (z : ℕ → ℕ)
    (hy : 2 ≤ y) (hX : X ≤ A * y)
    (hz : ∀ a ∈ (Icc 1 A).filter Even, 2 ≤ z a) :
    (Nat.primeCounting X : ℝ) - optimalSum X A z ≤ (smoothPrimes X y).card := by
  have h := primeCounting_le_smooth_add_of_pair_bounds X y A
    (fun a => optimalPairBound a (X / a) (z a)) hy hX
    (fun a ha => pair_le_optimalPairBound A a (X / a) z ha (hz a ha))
  change (Nat.primeCounting X : ℝ) ≤ (smoothPrimes X y).card + optimalSum X A z at h
  linarith

/-- A positive numerical margin supplies an actual pool of odd smooth primes. -/
theorem odd_pool_card (X y A K : ℕ) (z : ℕ → ℕ)
    (hy : 2 ≤ y) (hX : X ≤ A * y)
    (hz : ∀ a ∈ (Icc 1 A).filter Even, 2 ≤ z a)
    (hmargin : (K : ℝ) + 1 + optimalSum X A z ≤ Nat.primeCounting X) :
    K ≤ (P_smooth X y).card := by
  exact le_card_P_smooth_of_pair_bounds X y A K
    (fun a => optimalPairBound a (X / a) (z a)) hy hX
    (fun a ha => pair_le_optimalPairBound A a (X / a) z ha (hz a ha)) hmargin

/-- End-to-end finite certificate: an explicit optimized sieve margin produces
an inverse-totient target with quantitative size and multiplicity bounds. -/
theorem exists_totient_target (R S B A : ℕ) (z : ℕ → ℕ)
    (hRS : S + 3 ≤ R) (hB : max (R + 1) (S + 3) ≤ B)
    (hy : 2 ≤ B ^ S) (hX : B ^ R ≤ A * B ^ S)
    (hz : ∀ a ∈ (Icc 1 A).filter Even, 2 ≤ z a)
    (hmargin : ((B ^ (R - 1) : ℕ) : ℝ) + 1 + optimalSum (B ^ R) A z ≤
      Nat.primeCounting (B ^ R)) :
    ∃ n : ℕ, 2 ^ (B ^ (S + 1)) ≤ n ∧ n ≤ B ^ (R * B ^ (S + 1)) ∧
      B ^ ((R - (S + 3)) * B ^ (S + 1)) ≤ Erdos821Finite.gLocal n := by
  obtain ⟨hP, hsmooth⟩ := P_smooth_properties (B ^ R) (B ^ S)
  exact Erdos821SplitPowerPool.exists_target (P_smooth (B ^ R) (B ^ S)) R S B
    hRS hB hP hsmooth (odd_pool_card _ _ _ _ z hy hX hz hmargin)

/-- Numerical certificates at unbounded scales imply the explicit pool supply.
The displayed margin is a hypothesis, not a theorem about prime distribution. -/
theorem poolSupply_of_margins (R S : ℕ)
    (h : ∀ N : ℕ, ∃ B : ℕ, N ≤ B ∧ 2 ≤ B ^ S ∧
      ∃ A : ℕ, ∃ z : ℕ → ℕ,
        B ^ R ≤ A * B ^ S ∧
        (∀ a ∈ (Icc 1 A).filter Even, 2 ≤ z a) ∧
        ((B ^ (R - 1) : ℕ) : ℝ) + 1 + optimalSum (B ^ R) A z ≤
          Nat.primeCounting (B ^ R)) :
    Erdos821FixedExponent.PoolSupply R S := by
  intro N
  obtain ⟨B, hNB, hy, A, z, hX, hz, hmargin⟩ := h N
  obtain ⟨hP, hsmooth⟩ := P_smooth_properties (B ^ R) (B ^ S)
  exact ⟨B, hNB, P_smooth (B ^ R) (B ^ S), hP, hsmooth,
    odd_pool_card _ _ _ _ z hy hX hz hmargin⟩

end Erdos821.SievePool
