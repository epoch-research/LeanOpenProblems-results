import Submission.Erdos975DiagonalRootReduction
import Submission.Erdos975DiagonalGrowthReduction

/-!
# Exact moving-diagonal pairing with finitely many exceptions

The middle term records divisors `q` for which `n < q` and the complementary
divisor is also greater than `n`.  For `n > 0` this is exactly the band
`n < q < f(n)/n` with real division.  The small sum counts ordinary integer
divisibility, so the finitely many inputs for which `f(n) ≤ 0` are handled
explicitly.  In higher degree the residual of pairing has finite support;
we prove the stronger statement that the total residual is eventually a
fixed real constant.
-/

open Polynomial Filter Finset Topology Nat
namespace Erdos975MiddlePairingReduction

open Erdos975SourceAudit Erdos975QuadraticTransferGrowth
open Erdos975QuadraticTransferRoots Erdos975QuadraticTransferCounting
open Erdos975QuadraticTransferLimit Erdos975CutoffSmoothing
open Erdos975DiagonalRootReduction Erdos975DiagonalGrowthReduction

/-- The divisor-pair middle count at the moving cutoff `n`. -/
def diagonalMiddle (f : ℤ[X]) (n : ℕ) : ℕ := middle (value f n) n

/-- `M_N`, the sum of middle-divisor counts over positive inputs. -/
noncomputable def diagonalMiddleSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, (diagonalMiddle f n : ℝ)

/-- The same band expressed literally using the real quotient of the integer
value and the positive divisors of its absolute value. -/
noncomputable def realMiddleBand (f : ℤ[X]) (n : ℕ) : ℕ := by
  classical
  exact (((f.eval (n : ℤ)).natAbs.divisors).filter (fun q : ℕ ↦
    n < q ∧ (q : ℝ) < ((f.eval (n : ℤ) : ℤ) : ℝ) / (n : ℝ))).card

/-- A complement inequality is the ordinary strict hyperbola inequality,
including the case where `m / n` is not an integer. -/
theorem complement_lt_iff_real (m n q : ℕ) (hn : 0 < n) (hq : q ∈ m.divisors) :
    n < m / q ↔ (q : ℝ) < (m : ℝ) / (n : ℝ) := by
  have hqpos : 0 < q := Nat.pos_of_mem_divisors hq
  have hqdiv : q ∣ m := (Nat.mem_divisors.mp hq).1
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [lt_div_iff₀ hnR]
  constructor
  · intro h
    have hprod : n * q < m := by
      calc
        n * q < (m / q) * q := Nat.mul_lt_mul_of_pos_right h hqpos
        _ = m := Nat.div_mul_cancel hqdiv
    have hprod' : q * n < m := by simpa [Nat.mul_comm] using hprod
    exact_mod_cast hprod'
  · intro h
    have hprod' : q * n < m := by exact_mod_cast h
    have hprod : n * q < m := by simpa [Nat.mul_comm] using hprod'
    by_contra hnot
    have hle : m / q ≤ n := Nat.not_lt.mp hnot
    have hmul : (m / q) * q ≤ n * q := Nat.mul_le_mul_right q hle
    rw [Nat.div_mul_cancel hqdiv] at hmul
    omega

/-- For every positive input the paired middle count is exactly the literal
`n < q < f(n)/n` band, even for a nonpositive polynomial value. -/
theorem diagonalMiddle_eq_realMiddleBand (f : ℤ[X]) (n : ℕ) (hn : 0 < n) :
    diagonalMiddle f n = realMiddleBand f n := by
  classical
  by_cases hp : 0 < f.eval (n : ℤ)
  · have hvInt : ((value f n : ℕ) : ℤ) = f.eval (n : ℤ) :=
      Int.toNat_of_nonneg hp.le
    have haInt : (((f.eval (n : ℤ)).natAbs : ℕ) : ℤ) = f.eval (n : ℤ) :=
      Int.natAbs_of_nonneg hp.le
    have hvAbs : value f n = (f.eval (n : ℤ)).natAbs := by
      exact_mod_cast hvInt.trans haInt.symm
    have hvReal : (value f n : ℝ) = ((f.eval (n : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hvInt
    unfold diagonalMiddle middle realMiddleBand
    rw [← hvAbs, ← hvReal]
    apply congrArg Finset.card
    ext q
    simp only [mem_filter]
    constructor
    · rintro ⟨hq, hlo, hhi⟩
      exact ⟨hq, hlo, (complement_lt_iff_real (value f n) n q hn hq).mp hhi⟩
    · rintro ⟨hq, hlo, hhi⟩
      exact ⟨hq, hlo, (complement_lt_iff_real (value f n) n q hn hq).mpr hhi⟩
  · have hp' : f.eval (n : ℤ) ≤ 0 := by omega
    have hv0 : value f n = 0 := Int.toNat_of_nonpos hp'
    have hmid0 : diagonalMiddle f n = 0 := by simp [diagonalMiddle, middle, hv0]
    have hpR : ((f.eval (n : ℤ) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hp'
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hdiv : ((f.eval (n : ℤ) : ℤ) : ℝ) / (n : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hpR hnR
    have hband0 : realMiddleBand f n = 0 := by
      unfold realMiddleBand
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro q hq hcond
      have hqR : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      linarith [hcond.2]
    rw [hmid0, hband0]

/-- Membership in the literal middle band really is integer divisibility,
with both displayed strict inequalities. -/
theorem mem_realMiddleBand_iff (f : ℤ[X]) (n q : ℕ) :
    q ∈ ((f.eval (n : ℤ)).natAbs.divisors).filter (fun q : ℕ ↦
        n < q ∧ (q : ℝ) < ((f.eval (n : ℤ) : ℤ) : ℝ) / (n : ℝ)) ↔
      (q : ℤ) ∣ f.eval (n : ℤ) ∧ n < q ∧
        (q : ℝ) < ((f.eval (n : ℤ) : ℤ) : ℝ) / (n : ℝ) := by
  constructor
  · intro h
    obtain ⟨hq, hqn, htop⟩ := Finset.mem_filter.mp h
    have hdvd := (Nat.mem_divisors.mp hq).1
    exact ⟨Int.natCast_dvd.mpr hdvd, hqn, htop⟩
  · rintro ⟨hdvd, hqn, htop⟩
    have hz : f.eval (n : ℤ) ≠ 0 := by
      intro hz
      have hqR : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      simp only [hz, Int.cast_zero, zero_div] at htop
      linarith
    have hzabs : (f.eval (n : ℤ)).natAbs ≠ 0 := by simpa using hz
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hdvd, hzabs⟩, hqn, htop⟩

/-- The summatory middle term is exactly the sum of the literal bands. -/
theorem diagonalMiddleSum_eq_realBands (f : ℤ[X]) (N : ℕ) :
    diagonalMiddleSum f N = ∑ n ∈ Ioc 0 N, (realMiddleBand f n : ℝ) := by
  unfold diagonalMiddleSum
  apply Finset.sum_congr rfl
  intro n hn
  rw [diagonalMiddle_eq_realMiddleBand f n (mem_Ioc.mp hn).1]

/-- On positive values the integer small-divisor count agrees with the small
part of the divisor-pair partition of the natural value. -/
theorem naturalSmall_eq_diagonalSmall (f : ℤ[X]) (n : ℕ) (hv : 0 < value f n) :
    small (value f n) n = diagonalSmall f n := by
  classical
  unfold small diagonalSmall
  apply congrArg Finset.card
  ext q
  simp only [mem_filter, mem_Ioc]
  have hiff : ((q : ℤ) ∣ f.eval (n : ℤ)) ↔ q ∈ (value f n).divisors :=
    (Erdos975RootResidues.isRoot_natCast_iff_dvd f q n).symm.trans
      (root_iff_divisor f q n hv)
  constructor
  · rintro ⟨hq, hle⟩
    exact ⟨⟨Nat.pos_of_mem_divisors hq, hle⟩, hiff.mpr hq⟩
  · rintro ⟨⟨_, hle⟩, hq⟩
    exact ⟨hiff.mp hq, hle⟩

/-- Signed pointwise error in pairing the *actual* integer small-divisor
count and the truncated value used in the specification. -/
noncomputable def pairingResidual (f : ℤ[X]) (n : ℕ) : ℝ :=
  ((value f n).divisors.card : ℝ) - 2 * (diagonalSmall f n : ℝ) -
    (diagonalMiddle f n : ℝ)

/-- Once the value is larger than `n²`, the moving-cutoff partition is exact. -/
theorem pairingResidual_eq_zero (f : ℤ[X]) (n : ℕ) (h : n * n < value f n) :
    pairingResidual f n = 0 := by
  have hv : 0 < value f n := by omega
  have hp := Erdos975Pairing.divisor_pair_partition (value f n) n h
  change (value f n).divisors.card =
    2 * small (value f n) n + diagonalMiddle f n at hp
  rw [naturalSmall_eq_diagonalSmall f n hv] at hp
  have hpR : ((value f n).divisors.card : ℝ) =
      2 * (diagonalSmall f n : ℝ) + (diagonalMiddle f n : ℝ) := by
    exact_mod_cast hp
  unfold pairingResidual
  linarith

/-- Exact finite identity, including the zeroth summand and every exceptional
input. -/
theorem spec_sum_eq_paired_add_residual (f : ℤ[X]) (N : ℕ) :
    Erdos975.Erdos975Sum f (N : ℝ) =
      2 * diagonalSmallSum f N + diagonalMiddleSum f N +
        (((value f 0).divisors.card : ℝ) + ∑ n ∈ Ioc 0 N, pairingResidual f n) := by
  rw [spec_sum_eq_positive]
  unfold positiveDivisorSum diagonalSmallSum diagonalMiddleSum pairingResidual
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- With a square-dominating tail the residual sum stabilizes at a fixed
finite prefix. -/
theorem pairingResidual_sum_stable (f : ℤ[X]) (N T : ℕ) (hNT : T ≤ N)
    (htail : ∀ n : ℕ, T ≤ n → n * n < value f n) :
    (∑ n ∈ Ioc 0 N, pairingResidual f n) = ∑ n ∈ Ioc 0 T, pairingResidual f n := by
  symm
  apply Finset.sum_subset (Finset.Ioc_subset_Ioc_right hNT)
  intro n hn hnnot
  have hn0 := (mem_Ioc.mp hn).1
  have hnot : ¬ n ≤ T := by
    intro hle
    exact hnnot (mem_Ioc.mpr ⟨hn0, hle⟩)
  exact pairingResidual_eq_zero f n (htail n (by omega))

/-- **Exact eventual pairing.** This is stronger than an `O_f(1)` remainder:
for all sufficiently large `N` the remainder is one fixed real number. -/
theorem spec_eq_diagonal_pairing_eventually (f : ℤ[X])
    (htail : ∀ᶠ n : ℕ in atTop, n * n < value f n) :
    ∃ D : ℝ, ∀ᶠ N : ℕ in atTop,
      Erdos975.Erdos975Sum f (N : ℝ) =
        2 * diagonalSmallSum f N + diagonalMiddleSum f N + D := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp htail
  refine ⟨((value f 0).divisors.card : ℝ) +
    ∑ n ∈ Ioc 0 T, pairingResidual f n, ?_⟩
  filter_upwards [eventually_ge_atTop T] with N hN
  rw [spec_sum_eq_paired_add_residual, pairingResidual_sum_stable f N T hN hT]

/-- Every eventually positive integer polynomial of degree at least three
satisfies the exact eventual diagonal pairing. -/
theorem higher_degree_spec_eq_diagonal_pairing_eventually (f : ℤ[X])
    (hdeg : 3 ≤ f.natDegree) (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∃ D : ℝ, ∀ᶠ N : ℕ in atTop,
      Erdos975.Erdos975Sum f (N : ℝ) =
        2 * diagonalSmallSum f N + diagonalMiddleSum f N + D :=
  spec_eq_diagonal_pairing_eventually f (eventually_square_lt_value f hdeg hpos)

#print axioms complement_lt_iff_real
#print axioms diagonalMiddle_eq_realMiddleBand
#print axioms mem_realMiddleBand_iff
#print axioms diagonalMiddleSum_eq_realBands
#print axioms naturalSmall_eq_diagonalSmall
#print axioms pairingResidual_eq_zero
#print axioms spec_sum_eq_paired_add_residual
#print axioms spec_eq_diagonal_pairing_eventually
#print axioms higher_degree_spec_eq_diagonal_pairing_eventually

end Erdos975MiddlePairingReduction
