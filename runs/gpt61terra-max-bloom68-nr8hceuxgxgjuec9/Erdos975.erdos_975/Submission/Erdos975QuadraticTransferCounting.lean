import Submission.Erdos975QuadraticTransferRoots
import Submission.Erdos975Hyperbola

/-!
# Finite error bounds for the quadratic hyperbola transfer

For each modulus, a root can fail to lie in the lower half only in an initial
interval of length at most twice the modulus (apart from a fixed prefix).
Periodicity controls that interval by two root periods.  Conversely, the
square-root upper bound caps all the relevant moduli by a fixed multiple of
the cutoff.  No root-mean hypothesis is assumed in this module.
-/

open Polynomial Filter Finset Topology Nat

namespace Erdos975QuadraticTransferCounting

open Erdos975SourceAudit Erdos975Periodic Erdos975QuadraticTransferGrowth
open Erdos975QuadraticTransferRoots Erdos975CutoffSmoothing Erdos975Hyperbola

/-- The actual lower-half divisor condition. -/
def lowerPredicate (f : ℤ[X]) (q n : ℕ) : Prop :=
  q ∈ (value f n).divisors ∧ q ≤ Nat.sqrt (value f n)

noncomputable instance (f : ℤ[X]) (q : ℕ) : DecidablePred (lowerPredicate f q) := by
  unfold lowerPredicate
  infer_instance

/-- Count the lower-half divisors for a fixed modulus. -/
noncomputable def lowerCount (f : ℤ[X]) (q N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, if lowerPredicate f q n then 1 else 0

/-- The total lower-half divisor count, over positive inputs. -/
noncomputable def lowerSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, (small (value f n) (Nat.sqrt (value f n)) : ℝ)

/-- Summatory and harmonic root coefficients. -/
noncomputable def rhoSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ q ∈ Ioc 0 N, polynomialRootCoeff f q

noncomputable def rhoHarmonic (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ q ∈ Ioc 0 N, polynomialRootCoeff f q / (q : ℝ)

/-- Roots coincide with divisors at positive polynomial values. -/
theorem root_iff_divisor (f : ℤ[X]) (q n : ℕ) (hn : 0 < value f n) :
    rootPredicate f q n ↔ q ∈ (value f n).divisors := by
  have hnonneg : 0 ≤ f.eval (n : ℤ) := by
    by_contra h
    have hz : value f n = 0 := Int.toNat_of_nonpos (by omega)
    omega
  rw [rootPredicate_iff_dvd f q n hnonneg, Nat.mem_divisors]
  simp [hn.ne']

/-- An initial prefix contributes at most its length. -/
theorem early_count_le (T N : ℕ) :
    (∑ n ∈ Ioc 0 N, if n < T then (1 : ℝ) else 0) ≤ T := by
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _n ∈ range T, (1 : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_range.mpr (mem_filter.mp hn).2
      · intros; positivity
    _ = (T : ℝ) := by simp

/-- Limiting to `n ≤ q * k` cannot exceed `k` complete root periods. -/
theorem root_count_short_le (f : ℤ[X]) (q k N : ℕ) (hq : 0 < q) :
    (∑ n ∈ Ioc 0 N, if n ≤ q * k then
      if rootPredicate f q n then (1 : ℝ) else 0 else 0) ≤
      (k : ℝ) * polynomialRootCoeff f q := by
  rw [← rootCount_full_periods f q k hq]
  unfold rootCount Erdos975Periodic.count
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    have hi := mem_filter.mp hn
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hi.1).1, hi.2⟩
  · intro n _ _
    split_ifs <;> norm_num

/-- At most the fixed prefix is counted as an actual lower divisor without
being a root of the original polynomial. -/
theorem lowerCount_le_rootCount_add_prefix (f : ℤ[X]) (q N T : ℕ)
    (hpos : ∀ n : ℕ, T ≤ n → 0 < value f n) :
    lowerCount f q N ≤ rootCount f q N + T := by
  have hpoint (n : ℕ) :
      (if lowerPredicate f q n then (1 : ℝ) else 0) ≤
      (if rootPredicate f q n then 1 else 0) + (if n < T then 1 else 0) := by
    by_cases hl : lowerPredicate f q n
    · by_cases ht : n < T
      · simp [hl, ht]; split_ifs <;> norm_num
      · have hr : rootPredicate f q n :=
          (root_iff_divisor f q n (hpos n (by omega))).2 hl.1
        simp [hl, hr, ht]
    · simp [hl]; positivity
  have hsum := Finset.sum_le_sum (s := Ioc 0 N) (fun n _ ↦ hpoint n)
  simp only [Finset.sum_add_distrib] at hsum
  change lowerCount f q N ≤ rootCount f q N +
    (∑ n ∈ Ioc 0 N, if n < T then (1 : ℝ) else 0) at hsum
  linarith [early_count_le T N]

/-- A root not counted in the lower half is either in the fixed prefix or
in the interval `n ≤ 2q`; two root periods cover the latter. -/
theorem rootCount_le_lowerCount_add_periods (f : ℤ[X]) (q N T : ℕ) (hq : 0 < q)
    (htail : ∀ n : ℕ, T ≤ n → 0 < value f n ∧
      n ≤ 2 * (Nat.sqrt (value f n) + 1)) :
    rootCount f q N ≤ lowerCount f q N + 2 * polynomialRootCoeff f q + T := by
  have hpoint (n : ℕ) :
      (if rootPredicate f q n then (1 : ℝ) else 0) ≤
      (if lowerPredicate f q n then 1 else 0) +
        (if n ≤ q * 2 then if rootPredicate f q n then 1 else 0 else 0) +
        (if n < T then 1 else 0) := by
    by_cases hr : rootPredicate f q n
    · by_cases ht : n < T
      · simp [hr, ht]; split_ifs <;> norm_num
      · by_cases hs : n ≤ q * 2
        · simp [hr, hs, ht]; split_ifs <;> norm_num
        · obtain ⟨hv, hsq⟩ := htail n (by omega)
          have hqsmall : q ≤ Nat.sqrt (value f n) := by omega
          have hd : q ∈ (value f n).divisors := (root_iff_divisor f q n hv).1 hr
          have hl : lowerPredicate f q n := ⟨hd, hqsmall⟩
          simp [hr, hl, hs, ht]
    · simp [hr]; positivity
  have hsum := Finset.sum_le_sum (s := Ioc 0 N) (fun n _ ↦ hpoint n)
  simp only [Finset.sum_add_distrib] at hsum
  change rootCount f q N ≤ lowerCount f q N +
    (∑ n ∈ Ioc 0 N, if n ≤ q * 2 then
      if rootPredicate f q n then (1 : ℝ) else 0 else 0) +
    (∑ n ∈ Ioc 0 N, if n < T then (1 : ℝ) else 0) at hsum
  have hs := root_count_short_le f q 2 N hq
  have he := early_count_le T N
  norm_num at hs
  linarith

/-- The actual lower divisors fit inside the fixed range `q ≤ K N`. -/
theorem lowerSum_eq_modulus_sum (f : ℤ[X]) (N K : ℕ)
    (hbound : ∀ n : ℕ, 0 < n → Nat.sqrt (value f n) ≤ K * n) :
    lowerSum f N = ∑ q ∈ Ioc 0 (K * N), lowerCount f q N := by
  classical
  have hsmall (n : ℕ) (hn : n ∈ Ioc 0 N) :
      (small (value f n) (Nat.sqrt (value f n)) : ℝ) =
      ∑ q ∈ Ioc 0 (K * N), if lowerPredicate f q n then 1 else 0 := by
    have hcap : Nat.sqrt (value f n) ≤ K * N :=
      (hbound n (mem_Ioc.mp hn).1).trans (Nat.mul_le_mul_left K (mem_Ioc.mp hn).2)
    have hset : (value f n).divisors.filter (fun q ↦ q ≤ Nat.sqrt (value f n)) =
        (Ioc 0 (K * N)).filter (fun q ↦ lowerPredicate f q n) := by
      ext q
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [mem_Ioc, lowerPredicate]
      constructor
      · rintro ⟨hd, hs⟩
        have hmem := Nat.mem_divisors.mp hd
        have hv : 0 < value f n := Nat.pos_of_ne_zero hmem.2
        exact ⟨⟨Nat.pos_of_dvd_of_pos hmem.1 hv, hs.trans hcap⟩, hd, hs⟩
      · rintro ⟨_, hd, hs⟩
        exact ⟨hd, hs⟩
    rw [small, hset, ← Finset.sum_filter]
    simp
  calc
    lowerSum f N = ∑ n ∈ Ioc 0 N, ∑ q ∈ Ioc 0 (K * N),
        if lowerPredicate f q n then 1 else 0 := by
      unfold lowerSum
      exact Finset.sum_congr rfl (fun n hn ↦ hsmall n hn)
    _ = ∑ q ∈ Ioc 0 (K * N), lowerCount f q N := by
      rw [Finset.sum_comm]
      rfl

/-- Root counts summed over all positive moduli up to `N`. -/
noncomputable def rootRectangle (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ q ∈ Ioc 0 N, rootCount f q N

/-- Summing the one-period estimate gives the harmonic main term. -/
theorem rootRectangle_bounds (f : ℤ[X]) (N : ℕ) :
    (N : ℝ) * rhoHarmonic f N - rhoSum f N ≤ rootRectangle f N ∧
    rootRectangle f N ≤ (N : ℝ) * rhoHarmonic f N + rhoSum f N := by
  have hlo : (∑ q ∈ Ioc 0 N, polynomialRootCoeff f q * ((N : ℝ) / q - 1)) ≤
      rootRectangle f N := by
    unfold rootRectangle
    apply Finset.sum_le_sum
    intro q hq
    exact (rootCount_bounds f q N (mem_Ioc.mp hq).1).1
  have hhi : rootRectangle f N ≤
      ∑ q ∈ Ioc 0 N, polynomialRootCoeff f q * ((N : ℝ) / q + 1) := by
    unfold rootRectangle
    apply Finset.sum_le_sum
    intro q hq
    exact (rootCount_bounds f q N (mem_Ioc.mp hq).1).2
  have hlo' : (∑ q ∈ Ioc 0 N, polynomialRootCoeff f q * ((N : ℝ) / q - 1)) =
      (N : ℝ) * rhoHarmonic f N - rhoSum f N := by
    simp only [rhoHarmonic, rhoSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  have hhi' : (∑ q ∈ Ioc 0 N, polynomialRootCoeff f q * ((N : ℝ) / q + 1)) =
      (N : ℝ) * rhoHarmonic f N + rhoSum f N := by
    simp only [rhoHarmonic, rhoSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  rw [hlo'] at hlo
  rw [hhi'] at hhi
  exact ⟨hlo, hhi⟩

/-- The total lower-half count has a finite uniform error bounded by ordinary
root sums, plus the contribution of a fixed initial prefix. -/
theorem lowerSum_finite_bounds (f : ℤ[X]) (N K T : ℕ) (hK : 0 < K)
    (hupper : ∀ n : ℕ, 0 < n → Nat.sqrt (value f n) ≤ K * n)
    (htail : ∀ n : ℕ, T ≤ n → 0 < value f n ∧
      n ≤ 2 * (Nat.sqrt (value f n) + 1)) :
    (N : ℝ) * rhoHarmonic f N - 3 * rhoSum f N - (T : ℝ) * N ≤ lowerSum f N ∧
    lowerSum f N ≤ (N : ℝ) * rhoHarmonic f N + rhoSum f N +
      2 * rhoSum f (K * N) + (T : ℝ) * (K : ℝ) * N := by
  have hNKN : N ≤ K * N := Nat.le_mul_of_pos_left N hK
  have hpos : ∀ n : ℕ, T ≤ n → 0 < value f n := fun n hn ↦ (htail n hn).1
  have hsmall_le : (∑ q ∈ Ioc 0 N, lowerCount f q N) ≤ lowerSum f N := by
    rw [lowerSum_eq_modulus_sum f N K hupper]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hNKN)
    intro q hq hnot
    unfold lowerCount
    positivity
  have hcomp0 : rootRectangle f N ≤
      ∑ q ∈ Ioc 0 N, (lowerCount f q N + 2 * polynomialRootCoeff f q + (T : ℝ)) := by
    unfold rootRectangle
    apply Finset.sum_le_sum
    intro q hq
    exact rootCount_le_lowerCount_add_periods f q N T (mem_Ioc.mp hq).1 htail
  have hcomp_eq : (∑ q ∈ Ioc 0 N,
      (lowerCount f q N + 2 * polynomialRootCoeff f q + (T : ℝ))) =
      (∑ q ∈ Ioc 0 N, lowerCount f q N) + 2 * rhoSum f N + (T : ℝ) * N := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
    dsimp [rhoSum]
    ring
  rw [hcomp_eq] at hcomp0
  have hupper0 : lowerSum f N ≤
      ∑ q ∈ Ioc 0 (K * N), (rootCount f q N + (T : ℝ)) := by
    rw [lowerSum_eq_modulus_sum f N K hupper]
    apply Finset.sum_le_sum
    intro q hq
    exact lowerCount_le_rootCount_add_prefix f q N T hpos
  have hupper_eq : (∑ q ∈ Ioc 0 (K * N), (rootCount f q N + (T : ℝ))) =
      (∑ q ∈ Ioc 0 (K * N), rootCount f q N) + (T : ℝ) * (K : ℝ) * N := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
      Nat.sub_zero, nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [hupper_eq] at hupper0
  have hband : (∑ q ∈ Ioc N (K * N), rootCount f q N) ≤
      2 * rhoSum f (K * N) := by
    calc
      _ ≤ ∑ q ∈ Ioc N (K * N), 2 * polynomialRootCoeff f q := by
        apply Finset.sum_le_sum
        intro q hq
        have hq' := mem_Ioc.mp hq
        exact rootCount_le_two_rho f q N (by omega) (by omega)
      _ ≤ ∑ q ∈ Ioc 0 (K * N), 2 * polynomialRootCoeff f q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          have hq' := mem_Ioc.mp hq
          exact mem_Ioc.mpr ⟨by omega, hq'.2⟩
        · intro q _ _
          exact mul_nonneg (by norm_num) (rho_nonneg f q)
      _ = 2 * rhoSum f (K * N) := by rw [rhoSum, Finset.mul_sum]
  have hsplit := Finset.sum_Ioc_consecutive (fun q ↦ rootCount f q N)
    (show 0 ≤ N by omega) hNKN
  change rootRectangle f N + (∑ q ∈ Ioc N (K * N), rootCount f q N) = _ at hsplit
  have hr := rootRectangle_bounds f N
  constructor <;> linarith

#print axioms lowerSum_eq_modulus_sum
#print axioms rootRectangle_bounds
#print axioms lowerSum_finite_bounds

#print axioms root_iff_divisor
#print axioms lowerCount_le_rootCount_add_prefix
#print axioms rootCount_le_lowerCount_add_periods

end Erdos975QuadraticTransferCounting
