import FormalConjecturesUtil
import Submission.PrimeCoverEquivalence
import Submission.PrimeCoverCost
import Submission.PrimeCoverOptimality
import Submission.PrimeCoverBounded

/-!
# Erdős Problem 970

*References:*
- [erdosproblems.com/970](https://www.erdosproblems.com/970)
- [FGKMT18] Ford, Kevin and Green, Ben and Konyagin, Sergei and Maynard, James and Tao, Terence,
  *Long gaps between primes*. J. Amer. Math. Soc. (2018), 65-105.
- [Iw78] Iwaniec, Henryk, *On the problem of {J}acobsthal*. Demonstratio Math. (1978), 225--231.
-/

namespace Erdos970

/--
`IsJacobsthalBound k m` says that every interval of `m` consecutive integers contains an
integer coprime to every positive natural number having at most `k` distinct prime factors.
-/
def IsJacobsthalBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n

/--
Jacobsthal's function, uniformly parametrized by the maximum number of distinct prime factors.
-/
noncomputable def jacobsthalFunction (k : ℕ) : ℕ :=
  sInf {m : ℕ | IsJacobsthalBound k m}

/-- An elementary uniform bound; in particular the infimum defining the
function is taken over a nonempty set. -/
theorem isJacobsthalBound_factorial (k : ℕ) :
    IsJacobsthalBound k ((k + 1).factorial) :=
  PrimeCoverBasic.isJacobsthalBound_factorial k

theorem isJacobsthalBound_mono {k m M : ℕ}
    (h : IsJacobsthalBound k m) (hm : m ≤ M) : IsJacobsthalBound k M := by
  intro n hn hk a
  obtain ⟨i, hi, hc⟩ := h n hn hk a
  exact ⟨i, hi.trans_le hm, hc⟩

theorem isJacobsthalBound_pos {k m : ℕ} (h : IsJacobsthalBound k m) : 0 < m := by
  obtain ⟨i, hi, _⟩ := h 1 (by decide) (by simp) 0
  omega

/-- The infimum is an attained minimum, not the default value for an empty set. -/
theorem isJacobsthalBound_function (k : ℕ) :
    IsJacobsthalBound k (jacobsthalFunction k) :=
  Nat.sInf_mem (s := {m : ℕ | IsJacobsthalBound k m})
    ⟨(k + 1).factorial, isJacobsthalBound_factorial k⟩

theorem jacobsthalFunction_pos (k : ℕ) : 0 < jacobsthalFunction k :=
  isJacobsthalBound_pos (isJacobsthalBound_function k)

theorem jacobsthalFunction_le_factorial (k : ℕ) :
    jacobsthalFunction k ≤ (k + 1).factorial :=
  Nat.sInf_le (isJacobsthalBound_factorial k)

theorem isJacobsthalBound_iff_function_le (k m : ℕ) :
    IsJacobsthalBound k m ↔ jacobsthalFunction k ≤ m := by
  constructor
  · intro h
    exact Nat.sInf_le h
  · exact isJacobsthalBound_mono (isJacobsthalBound_function k)

/-- Exact interval-covering formulation, with arbitrary phases at distinct primes. -/
theorem isJacobsthalBound_iff_no_primeCover (k m : ℕ) :
    IsJacobsthalBound k m ↔
      ¬ (∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
        s.card ≤ k ∧ (∀ p ∈ s, Nat.Prime p) ∧ PrimeCoverBasic.Covers s r m) :=
  PrimeCoverBasic.isJacobsthalBound_iff_no_cover k m

/-- A natural-number constant suffices for the original real-valued assertion. -/
theorem quadratic_bound_iff_nat_bound :
    (∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ C * k ^ 2) ↔
    (∃ B : ℕ, 0 < B ∧ ∀ k : ℕ, 0 < k → IsJacobsthalBound k (B * k ^ 2)) := by
  constructor
  · rintro ⟨C, hCpos, hC⟩
    obtain ⟨B, hB⟩ := exists_nat_gt C
    refine ⟨B, ?_, ?_⟩
    · exact_mod_cast hCpos.trans hB
    · intro k hk
      apply (isJacobsthalBound_iff_function_le k _).mpr
      have hreal : (jacobsthalFunction k : ℝ) ≤ (B : ℝ) * (k : ℝ) ^ 2 :=
        (hC k hk).trans (mul_le_mul_of_nonneg_right hB.le (sq_nonneg _))
      exact_mod_cast hreal
  · rintro ⟨B, hB, h⟩
    refine ⟨(B : ℝ), by exact_mod_cast hB, ?_⟩
    intro k hk
    have hnat := (isJacobsthalBound_iff_function_le k _).mp (h k hk)
    exact_mod_cast hnat

/-- The least uniform interval bound is the generalized inverse of the explicit
finite covering cost. -/
theorem function_le_iff_lt_coverCost (k L : ℕ) :
    jacobsthalFunction k ≤ L ↔ k < PrimeCoverCost.coverCost L :=
  (isJacobsthalBound_iff_function_le k L).symm.trans
    (PrimeCoverCost.isJacobsthalBound_iff_lt_coverCost k L)

theorem coverCost_le_iff_lt_function (L k : ℕ) :
    PrimeCoverCost.coverCost L ≤ k ↔ L < jacobsthalFunction k := by
  have h := not_congr (function_le_iff_lt_coverCost k L)
  simpa only [not_le, not_lt] using h.symm

/-- With enough available primes, a bounded-prime covering test is equivalent
to the unrestricted Jacobsthal condition. Singleton primes need not be large. -/
theorem isJacobsthalBound_iff_no_bounded_primeCover (k L B : ℕ)
    (hLB : L ≤ B + 1) (hkB : k ≤ Nat.primeCounting B) :
    IsJacobsthalBound k L ↔
      ¬ (∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
        s.card ≤ k ∧ (∀ p ∈ s, Nat.Prime p ∧ p ≤ B) ∧
          PrimeCoverBasic.Covers s r L) := by
  rw [← PrimeCoverCost.coverCost_le_iff_bounded_cover L k B hLB hkB, not_le]
  exact (isJacobsthalBound_iff_function_le k L).trans
    (function_le_iff_lt_coverCost k L)

/-- The global cover cost increases by exactly one at each Jacobsthal value. -/
theorem coverCost_function (k : ℕ) :
    PrimeCoverCost.coverCost (jacobsthalFunction k) = k + 1 := by
  have hpos := jacobsthalFunction_pos k
  have hlo : k < PrimeCoverCost.coverCost (jacobsthalFunction k) :=
    (function_le_iff_lt_coverCost k _).mp le_rfl
  have hprev : PrimeCoverCost.coverCost (jacobsthalFunction k - 1) ≤ k :=
    (coverCost_le_iff_lt_function _ k).mpr (by omega)
  have hstep := PrimeCoverCost.coverCost_succ_le (jacobsthalFunction k - 1)
  have heq : jacobsthalFunction k - 1 + 1 = jacobsthalFunction k := by omega
  rw [heq] at hstep
  omega

/-- A longest cover at rank `k` really has global minimum cost `k`. -/
theorem coverCost_function_pred (k : ℕ) :
    PrimeCoverCost.coverCost (jacobsthalFunction k - 1) = k := by
  have hpos := jacobsthalFunction_pos k
  have hprev : PrimeCoverCost.coverCost (jacobsthalFunction k - 1) ≤ k :=
    (coverCost_le_iff_lt_function _ k).mpr (by omega)
  have hstep := PrimeCoverCost.coverCost_succ_le (jacobsthalFunction k - 1)
  have heq : jacobsthalFunction k - 1 + 1 = jacobsthalFunction k := by omega
  rw [heq, coverCost_function] at hstep
  omega

/-- Adding a fresh singleton at a maximum endpoint makes the uniform function
strictly increase, including at rank zero. -/
theorem jacobsthalFunction_lt_succ (k : ℕ) :
    jacobsthalFunction k < jacobsthalFunction (k + 1) := by
  apply (coverCost_le_iff_lt_function _ (k + 1)).mp
  rw [coverCost_function]

theorem jacobsthalFunction_strictMono : StrictMono jacobsthalFunction :=
  strictMono_nat_of_lt_succ jacobsthalFunction_lt_succ

/-- The extremal length has an actual prime cover with exactly `k` primes;
there is no bounded-prime or primorial-extremality assumption. -/
theorem exists_rank_extremal_cover (k : ℕ) :
    ∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
      s.card = k ∧ (∀ p ∈ s, Nat.Prime p) ∧
      PrimeCoverBasic.Covers s r (jacobsthalFunction k - 1) := by
  obtain ⟨s, r, hs, hp, hc⟩ :=
    PrimeCoverCost.exists_optimal_cover (jacobsthalFunction k - 1)
  exact ⟨s, r, hs.trans (coverCost_function_pred k), hp, hc⟩

/-- A completely finite-cost reformulation of the conjecture. The remaining
inequality is uniform in the interval length; finite examples alone do not
establish it. -/
theorem quadratic_bound_iff_cost_bound :
    (∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ C * k ^ 2) ↔
    (∃ B : ℕ, 0 < B ∧ ∀ L : ℕ, 0 < L →
      L < B * (PrimeCoverCost.coverCost L) ^ 2) := by
  rw [quadratic_bound_iff_nat_bound]
  constructor
  · rintro ⟨B, hB, h⟩
    refine ⟨B, hB, ?_⟩
    intro L hL
    have hc : 0 < PrimeCoverCost.coverCost L := by
      have := (PrimeCoverCost.coverCost_eq_zero_iff L).not.mpr hL.ne'
      omega
    have hlt : L < jacobsthalFunction (PrimeCoverCost.coverCost L) :=
      (coverCost_le_iff_lt_function L _).mp le_rfl
    exact hlt.trans_le ((isJacobsthalBound_iff_function_le _ _).mp (h _ hc))
  · rintro ⟨B, hB, h⟩
    refine ⟨B, hB, ?_⟩
    intro k hk
    apply (isJacobsthalBound_iff_function_le k _).mpr
    by_contra! hbad
    have hc : PrimeCoverCost.coverCost (B * k ^ 2) ≤ k :=
      (coverCost_le_iff_lt_function _ _).mpr hbad
    have hlt := h (B * k ^ 2) (by positivity)
    have hsq : (PrimeCoverCost.coverCost (B * k ^ 2)) ^ 2 ≤ k ^ 2 := by
      gcongr
    exact (Nat.lt_irrefl (B * k ^ 2))
      (hlt.trans_le (Nat.mul_le_mul_left B hsq))

/-- To prove the quadratic bound, it suffices to exclude bounded-prime covers
at that scale. Large singleton primes require no separate treatment. The
uniform exclusion hypothesis is the remaining, unproved mathematical input. -/
theorem quadratic_bound_of_bounded_primeCover_exclusion (B : ℕ) (hB : 256 ≤ B)
    (h : ∀ k : ℕ, 0 < k →
      ¬ (∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
        s.card ≤ k ∧ (∀ p ∈ s, Nat.Prime p ∧ p ≤ B * k ^ 2) ∧
          PrimeCoverBasic.Covers s r (B * k ^ 2))) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  apply quadratic_bound_iff_nat_bound.mpr
  refine ⟨B, by omega, ?_⟩
  intro k hk
  have hp : k ≤ Nat.primeCounting (B * k ^ 2) :=
    PrimeCoverCost.rank_le_primeCounting_of_sq_le (Nat.mul_le_mul_right (k ^ 2) hB)
  exact (isJacobsthalBound_iff_no_bounded_primeCover k (B * k ^ 2) (B * k ^ 2)
    (Nat.le_succ _) hp).mpr (h k hk)

/-- A uniform inequality for every finite residue assignment suffices; all
number-theoretic and infimum reductions are contained in the preceding lemmas. -/
theorem quadratic_bound_of_assignment_bound (B : ℕ) (hB : 0 < B)
    (h : ∀ L : ℕ, 0 < L → ∀ R : PrimeCoverCost.Assignment L,
      L < B * (PrimeCoverCost.assignmentCost R) ^ 2) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  apply quadratic_bound_iff_cost_bound.mpr
  refine ⟨B, hB, ?_⟩
  intro L hL
  obtain ⟨R, hR⟩ := PrimeCoverCost.coverCost_attained L
  simpa only [hR] using h L hL R

/--
Let $h(k)$ be Jacobsthal's function, defined to as the minimal $m$ such that, if $n$ has at most $k$ prime factors, then in any set of $m$ consecutive integers there exists an integer coprime to $n$. Determine the order of magnitude of $h(k)$. In particular, is it true that $$h(k) \ll k^2?$$
-/
theorem erdos_970 : 
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  sorry

end Erdos970

theorem Erdos970.erdos_970.disproof : ¬ (type_of% @Erdos970.erdos_970) := sorry
