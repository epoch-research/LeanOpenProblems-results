import Submission.Erdos975PowerTail975
import Submission.Erdos975ExceptionalSets975

/-!
# Finite large-prime-power exceptional-set sieve

For any integral polynomial with a uniform bound on its numbers of roots
modulo prime powers, this module bounds the number of `1 ≤ n ≤ N` for which
`f(n)` is divisible by a large proper power of a prime `p` with `p² ≤ N`.
The power in the definition is not required to be at most `N`: the reduction
lemma proves this can be arranged when the threshold squared is at most `N`.
The estimates work for signed and zero values of the polynomial as well.
-/

open Finset Polynomial
namespace Erdos975PowerExceptional975

open Erdos975PowerTail975 Erdos975WeightedSieve975 Erdos975SourceAudit

/-- Reduce an arbitrary power above the threshold to one not exceeding `N`.
Neither primality nor divisibility is needed here. -/
theorem reduce_proper_power_to_cutoff (N p k : ℕ) (T : ℝ)
    (hp : 2 ≤ p) (hk : 2 ≤ k) (hpN : p ^ 2 ≤ N)
    (hT : 0 ≤ T) (hTN : T ^ 2 ≤ (N : ℝ))
    (hlarge : T ≤ ((p ^ k : ℕ) : ℝ)) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ k ∧ p ^ j ≤ N ∧ T ≤ ((p ^ j : ℕ) : ℝ) := by
  have hppos : 0 < p := by omega
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.pow_pos hppos) hpN
  let r := Nat.log p N
  have hr : 2 ≤ r := Nat.le_log_of_pow_le (by omega) hpN
  let j := min k r
  have hj2 : 2 ≤ j := le_min hk hr
  have hjk : j ≤ k := min_le_left _ _
  have hjr : j ≤ r := min_le_right _ _
  have hjN : p ^ j ≤ N := Nat.pow_le_of_le_log (by omega) hjr
  have hp2R : (p : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hpN
  have hpt2 : ((p : ℝ) * T) ^ 2 ≤ (N : ℝ) ^ 2 := by
    have hh := mul_le_mul hp2R hTN (sq_nonneg T) (by positivity : (0 : ℝ) ≤ N)
    nlinarith [hh]
  have hpt : (p : ℝ) * T ≤ (N : ℝ) :=
    (sq_le_sq₀ (mul_nonneg (by positivity) hT) (by positivity)).mp hpt2
  have hjlarge : T ≤ ((p ^ j : ℕ) : ℝ) := by
    by_cases hkr : k ≤ r
    · have hjeq : j = k := min_eq_left hkr
      simpa only [hjeq] using hlarge
    · have hjeq : j = r := min_eq_right (by omega)
      rw [hjeq]
      by_contra hnot
      have hsmall : ((p ^ r : ℕ) : ℝ) < T := lt_of_not_ge hnot
      have hsucc : N < p * p ^ r := by
        have h := Nat.lt_pow_succ_log_self (by omega : 1 < p) N
        simpa only [r, pow_succ, Nat.mul_comm, Nat.succ_eq_add_one] using h
      have hsuccR : (N : ℝ) < (p : ℝ) * ((p ^ r : ℕ) : ℝ) := by exact_mod_cast hsucc
      have hlt := mul_lt_mul_of_pos_left hsmall (show (0 : ℝ) < p by exact_mod_cast hppos)
      linarith
  exact ⟨j, hj2, hjk, hjN, hjlarge⟩

/-- Inputs with a proper prime-power divisor above the real threshold.  The
prime is required to have square at most `N`, but the original power itself
may be arbitrarily large.  Integer divisibility covers negative and zero
polynomial values without rounding conventions. -/
noncomputable def largePowerInputs (f : ℤ[X]) (N : ℕ) (T : ℝ) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter (fun n ↦ ∃ p k : ℕ,
    p.Prime ∧ p ^ 2 ≤ N ∧ 2 ≤ k ∧ T ≤ ((p ^ k : ℕ) : ℝ) ∧
      ((p ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ))

/-- The exceptional set is always a subset of the positive input interval. -/
theorem largePowerInputs_subset (f : ℤ[X]) (N : ℕ) (T : ℝ) :
    largePowerInputs f N T ⊆ Ioc 0 N := by
  classical
  intro n hn
  exact (mem_filter.mp hn).1

/-- Raising the cutoff can only shrink the exceptional set. -/
theorem largePowerInputs_antitone (f : ℤ[X]) (N : ℕ) {T U : ℝ} (hTU : T ≤ U) :
    largePowerInputs f N U ⊆ largePowerInputs f N T := by
  classical
  intro n hn
  obtain ⟨hnI, p, k, hp, hpN, hk, hU, hdvd⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hnI, p, k, hp, hpN, hk, hTU.trans hU, hdvd⟩

/-- Prime-base members of the finite proper-power index set. -/
noncomputable def primePowerPairs (N : ℕ) (T : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (properPowerPairs N T).filter (fun pk ↦ pk.1.Prime)

/-- Positive inputs up to `N` solving the polynomial congruence modulo `q`. -/
noncomputable def rootInputs (f : ℤ[X]) (q N : ℕ) : Finset ℕ :=
  (Ioc 0 N).filter (rootPredicate f q)

/-- The finite root set and the periodic-counting module's real count agree. -/
theorem rootInputs_card_eq_rootCount (f : ℤ[X]) (q N : ℕ) :
    ((rootInputs f q N).card : ℝ) = rootCount f q N := by
  classical
  unfold rootInputs rootCount Erdos975Periodic.count
  exact (Erdos975Periodic.sum_indicator (rootPredicate f q) (Ioc 0 N)).symm

/-- Every exceptional input is covered by a prime power in the finite index
set.  The covering prime power divides the original one. -/
theorem largePowerInputs_subset_biUnion (f : ℤ[X]) (N : ℕ) (T : ℝ)
    (hT : 0 ≤ T) (hTN : T ^ 2 ≤ (N : ℝ)) :
    largePowerInputs f N T ⊆
      (primePowerPairs N T).biUnion (fun pk ↦ rootInputs f (pk.1 ^ pk.2) N) := by
  classical
  intro n hn
  obtain ⟨hnI, p, k, hp, hpN, hk, hlarge, hdvd⟩ := mem_filter.mp hn
  obtain ⟨j, hj2, hjk, hjN, hjlarge⟩ :=
    reduce_proper_power_to_cutoff N p k T hp.two_le hk hpN hT hTN hlarge
  have hdvd' : ((p ^ j : ℕ) : ℤ) ∣ f.eval (n : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hjk)) hdvd
  apply mem_biUnion.mpr
  refine ⟨(p, j), ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_properPowerPairs N p j T hp.two_le hj2 hjN hjlarge, hp⟩
  · exact mem_filter.mpr ⟨hnI, hdvd'⟩

/-- The finite union bound combined with periodic root counting.  The prime
power in the original definition is not assumed to be at most `N`. -/
theorem largePowerInputs_card_le_reciprocal (f : ℤ[X]) (N : ℕ) (T C : ℝ)
    (hT : 0 ≤ T) (hTN : T ^ 2 ≤ (N : ℝ)) (hC : 0 ≤ C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
      polynomialRootCoeff f (p ^ k) ≤ C) :
    ((largePowerInputs f N T).card : ℝ) ≤
      2 * (N : ℝ) * C * properPowerReciprocal N T := by
  classical
  let S := primePowerPairs N T
  let R : ℕ × ℕ → Finset ℕ := fun pk ↦ rootInputs f (pk.1 ^ pk.2) N
  have hcard : (largePowerInputs f N T).card ≤ ∑ pk ∈ S, (R pk).card :=
    (Finset.card_le_card (largePowerInputs_subset_biUnion f N T hT hTN)).trans
      Finset.card_biUnion_le
  have hcardR : ((largePowerInputs f N T).card : ℝ) ≤
      ∑ pk ∈ S, rootCount f (pk.1 ^ pk.2) N := by
    have hc : ((largePowerInputs f N T).card : ℝ) ≤
        ((∑ pk ∈ S, (R pk).card : ℕ) : ℝ) := by exact_mod_cast hcard
    simpa only [Nat.cast_sum, R, rootInputs_card_eq_rootCount] using hc
  have hpoint : ∀ pk ∈ S, rootCount f (pk.1 ^ pk.2) N ≤
      2 * (N : ℝ) * C / ((pk.1 ^ pk.2 : ℕ) : ℝ) := by
    intro pk hpk
    have hprime := (mem_filter.mp hpk).2
    have hpair := mem_filter.mp (mem_filter.mp hpk).1
    have hk := (mem_Icc.mp (mem_product.mp hpair.1).2).1
    have hqN := hpair.2.1
    have hqpos : 0 < pk.1 ^ pk.2 := Nat.pow_pos hprime.pos
    have hrc := rootCount_le_density f (pk.1 ^ pk.2) N hqpos hqN
    have hρ := hroot pk.1 hprime pk.2 (by omega)
    calc
      _ ≤ 2 * (N : ℝ) * polynomialRootCoeff f (pk.1 ^ pk.2) /
          ((pk.1 ^ pk.2 : ℕ) : ℝ) := hrc
      _ ≤ 2 * (N : ℝ) * C / ((pk.1 ^ pk.2 : ℕ) : ℝ) := by gcongr
  have hsum : (∑ pk ∈ S, rootCount f (pk.1 ^ pk.2) N) ≤
      (2 * (N : ℝ) * C) * ∑ pk ∈ S, (1 : ℝ) / ((pk.1 ^ pk.2 : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ pk ∈ S, 2 * (N : ℝ) * C / ((pk.1 ^ pk.2 : ℕ) : ℝ) :=
        Finset.sum_le_sum hpoint
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro pk hpk
        ring
  have hrec : (∑ pk ∈ S, (1 : ℝ) / ((pk.1 ^ pk.2 : ℕ) : ℝ)) ≤
      properPowerReciprocal N T := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro pk _ _
    positivity
  exact hcardR.trans (hsum.trans (mul_le_mul_of_nonneg_left hrec (by positivity)))

/-- Explicit all-`N` finite sieve bound; `T` and `D` are real, and all
integer cutoffs are handled by the preceding reduction lemma. -/
theorem largePowerInputs_card_le_log_sq (f : ℤ[X]) (N : ℕ) (T D C : ℝ)
    (hN : 1 ≤ N) (hT : 0 ≤ T) (hTN : T ^ 2 ≤ (N : ℝ))
    (hD : 0 < D) (hDT : D ^ 2 ≤ T) (hC : 0 ≤ C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
      polynomialRootCoeff f (p ^ k) ≤ C) :
    ((largePowerInputs f N T).card : ℝ) ≤
      4 * C * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 / D := by
  have hcard := largePowerInputs_card_le_reciprocal f N T C hT hTN hC hroot
  have htail := properPowerReciprocal_le_log_sq N T D hN hD hDT
  calc
    _ ≤ 2 * (N : ℝ) * C * properPowerReciprocal N T := hcard
    _ ≤ 2 * (N : ℝ) * C * (2 * (1 + Real.log (N : ℝ)) ^ 2 / D) := by gcongr
    _ = _ := by ring

#print axioms reduce_proper_power_to_cutoff
#print axioms largePowerInputs_subset
#print axioms largePowerInputs_antitone
#print axioms rootInputs_card_eq_rootCount
#print axioms largePowerInputs_subset_biUnion
#print axioms largePowerInputs_card_le_reciprocal
#print axioms largePowerInputs_card_le_log_sq

end Erdos975PowerExceptional975
