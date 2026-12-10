import FormalConjecturesUtil
import Submission.Covering
import Submission.Exponential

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

/- The following elementary facts justify the minimum in the definition.
The factorial estimate proves finiteness; it does not imply the quadratic conjecture. -/

theorem isJacobsthalBound_factorial (k : ℕ) : IsJacobsthalBound k (k + 1).factorial := by
  intro n hn hcard a
  obtain ⟨i, hi, hgood⟩ := PrimeCovering.exists_lt_factorial_not_dvd k n.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hcard a 1 (by
      intro p hp
      simpa only [Int.natCast_dvd, Int.natAbs_one, Nat.dvd_one] using
        (Nat.prime_of_mem_primeFactors hp).ne_one)
  refine ⟨i, hi, Nat.coprime_comm.mp ?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hpn hpi
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
  apply hgood p hmem
  simpa only [one_mul] using Int.natCast_dvd.mpr hpi

theorem jacobsthal_bound_set_nonempty (k : ℕ) :
    {m : ℕ | IsJacobsthalBound k m}.Nonempty :=
  ⟨_, isJacobsthalBound_factorial k⟩

theorem isJacobsthalBound_mono {k m m' : ℕ} (h : IsJacobsthalBound k m) (hle : m ≤ m') :
    IsJacobsthalBound k m' := by
  intro n hn hk a
  obtain ⟨i, hi, hc⟩ := h n hn hk a
  exact ⟨i, hi.trans_le hle, hc⟩

theorem isJacobsthalBound_jacobsthalFunction (k : ℕ) :
    IsJacobsthalBound k (jacobsthalFunction k) := by
  exact Nat.sInf_mem (jacobsthal_bound_set_nonempty k)

theorem jacobsthalFunction_le_iff {k m : ℕ} :
    jacobsthalFunction k ≤ m ↔ IsJacobsthalBound k m := by
  constructor
  · exact isJacobsthalBound_mono (isJacobsthalBound_jacobsthalFunction k)
  · intro h
    exact Nat.sInf_le h

theorem jacobsthalFunction_le_factorial (k : ℕ) :
    jacobsthalFunction k ≤ (k + 1).factorial :=
  jacobsthalFunction_le_iff.mpr (isJacobsthalBound_factorial k)

/-- The exponential Kanold bound, obtained independently of the conjecture. -/
theorem isJacobsthalBound_two_pow (k : ℕ) : IsJacobsthalBound k (2 ^ k) :=
  fun n hn hcard a => PrimeCovering.exists_lt_two_pow_coprime k n hn hcard a

theorem jacobsthalFunction_le_two_pow (k : ℕ) : jacobsthalFunction k ≤ 2 ^ k :=
  jacobsthalFunction_le_iff.mpr (isJacobsthalBound_two_pow k)

theorem not_isJacobsthalBound_zero (k : ℕ) : ¬ IsJacobsthalBound k 0 := by
  intro h
  obtain ⟨i, hi, _⟩ := h 1 (by decide) (by simp) 0
  omega

theorem jacobsthalFunction_pos (k : ℕ) : 0 < jacobsthalFunction k := by
  by_contra! h
  have hz : jacobsthalFunction k = 0 := Nat.eq_zero_of_le_zero h
  have hm := isJacobsthalBound_jacobsthalFunction k
  rw [hz] at hm
  exact not_isJacobsthalBound_zero k hm

@[simp] theorem jacobsthalFunction_zero : jacobsthalFunction 0 = 1 := by
  have h₁ := jacobsthalFunction_pos 0
  have h₂ := jacobsthalFunction_le_factorial 0
  norm_num at h₂
  omega

@[simp] theorem jacobsthalFunction_one : jacobsthalFunction 1 = 2 := by
  have h₂ := jacobsthalFunction_le_factorial 1
  norm_num at h₂
  have hn : ¬ IsJacobsthalBound 1 1 := by
    intro h
    obtain ⟨i, hi, hc⟩ := h 2 (by decide) (by norm_num) 0
    have : i = 0 := by omega
    subst i
    norm_num at hc
  have h₁ : 1 < jacobsthalFunction 1 := by
    by_contra! h
    exact hn (jacobsthalFunction_le_iff.mp h)
  omega

theorem quadratic_bound_iff_nat :
    (∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ C * k ^ 2) ↔
    ∃ A : ℕ, 0 < A ∧ ∀ k : ℕ, 0 < k → IsJacobsthalBound k (A * k ^ 2) := by
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨A, hA⟩ := exists_nat_gt C
    have hApos : 0 < A := by exact_mod_cast (hC.trans hA)
    refine ⟨A, hApos, fun k hk => jacobsthalFunction_le_iff.mp ?_⟩
    have h' : (jacobsthalFunction k : ℝ) ≤ (A : ℝ) * (k : ℝ) ^ 2 :=
      (h k hk).trans (mul_le_mul_of_nonneg_right hA.le (sq_nonneg _))
    exact_mod_cast h'
  · rintro ⟨A, hA, h⟩
    refine ⟨A, by exact_mod_cast hA, fun k hk => ?_⟩
    have h' := jacobsthalFunction_le_iff.mpr (h k hk)
    exact_mod_cast h'

/--
Let $h(k)$ be Jacobsthal's function, defined to as the minimal $m$ such that, if $n$ has at most $k$ prime factors, then in any set of $m$ consecutive integers there exists an integer coprime to $n$. Determine the order of magnitude of $h(k)$. In particular, is it true that $$h(k) \ll k^2?$$
-/
theorem erdos_970 : 
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  sorry

end Erdos970

theorem Erdos970.erdos_970.disproof : ¬ (type_of% @Erdos970.erdos_970) := sorry
