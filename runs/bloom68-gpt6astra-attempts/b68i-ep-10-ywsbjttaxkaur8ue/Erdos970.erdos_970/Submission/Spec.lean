import FormalConjecturesUtil
import Submission.Basic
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

/-- A uniform elementary bound; in particular, the defining infimum is over a nonempty set. -/
theorem isJacobsthalBound_factorial (k : ℕ) :
    IsJacobsthalBound k (k + 1).factorial := by
  intro n hn hcard a
  exact JacobsthalAux.exists_coprime_shift_factorial k n hn hcard a

theorem IsJacobsthalBound.mono {k m l : ℕ} (h : IsJacobsthalBound k m)
    (hml : m ≤ l) : IsJacobsthalBound k l := by
  intro n hn hcard a
  obtain ⟨i, hi, hcop⟩ := h n hn hcard a
  exact ⟨i, hi.trans_le hml, hcop⟩

theorem IsJacobsthalBound.of_le {k l m : ℕ} (h : IsJacobsthalBound l m)
    (hkl : k ≤ l) : IsJacobsthalBound k m := by
  intro n hn hcard
  exact h n hn (hcard.trans hkl)

theorem jacobsthalFunction_isBound (k : ℕ) :
    IsJacobsthalBound k (jacobsthalFunction k) := by
  exact Nat.sInf_mem (s := {m : ℕ | IsJacobsthalBound k m})
    ⟨(k + 1).factorial, isJacobsthalBound_factorial k⟩

theorem jacobsthalFunction_le_iff {k m : ℕ} :
    jacobsthalFunction k ≤ m ↔ IsJacobsthalBound k m := by
  constructor
  · exact fun h => (jacobsthalFunction_isBound k).mono h
  · exact fun h => Nat.sInf_le h

theorem jacobsthalFunction_pos (k : ℕ) : 0 < jacobsthalFunction k := by
  obtain ⟨i, hi, _⟩ := jacobsthalFunction_isBound k 1 (by omega) (by simp) 0
  omega

theorem jacobsthalFunction_mono : Monotone jacobsthalFunction := by
  intro k l hkl
  exact jacobsthalFunction_le_iff.mpr ((jacobsthalFunction_isBound l).of_le hkl)

theorem jacobsthalFunction_le_factorial (k : ℕ) :
    jacobsthalFunction k ≤ (k + 1).factorial :=
  jacobsthalFunction_le_iff.mpr (isJacobsthalBound_factorial k)

/-- The uniform exponential bound, proved independently of the conjecture. -/
theorem isJacobsthalBound_two_pow (k : ℕ) : IsJacobsthalBound k (2 ^ k) := by
  intro n hn hcard a
  exact JacobsthalAux.exists_coprime_shift_two_pow k n hn hcard a

theorem jacobsthalFunction_le_two_pow (k : ℕ) : jacobsthalFunction k ≤ 2 ^ k :=
  jacobsthalFunction_le_iff.mpr (isJacobsthalBound_two_pow k)

@[simp] theorem jacobsthalFunction_zero : jacobsthalFunction 0 = 1 := by
  have hlo := jacobsthalFunction_pos 0
  have hhi := jacobsthalFunction_le_factorial 0
  norm_num at hhi
  omega

@[simp] theorem jacobsthalFunction_one : jacobsthalFunction 1 = 2 := by
  have hhi := jacobsthalFunction_le_factorial 1
  norm_num at hhi
  obtain ⟨i, hi, hcop⟩ := jacobsthalFunction_isBound 1 2 (by omega)
    (by simp [Nat.prime_two.primeFactors]) 0
  have hi0 : i ≠ 0 := by
    rintro rfl
    norm_num at hcop
  omega

/-- The real-valued asymptotic statement is equivalent to an integer interval bound. -/
theorem quadratic_bound_iff :
    (∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ C * k ^ 2) ↔
    (∃ A : ℕ, 0 < A ∧ ∀ k : ℕ, 0 < k → IsJacobsthalBound k (A * k ^ 2)) := by
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨A, hCA⟩ := exists_nat_gt C
    have hA : 0 < A := by exact_mod_cast (hC.trans hCA)
    refine ⟨A, hA, fun k hk => jacobsthalFunction_le_iff.mp ?_⟩
    have hb : (jacobsthalFunction k : ℝ) ≤ (A : ℝ) * (k : ℝ) ^ 2 :=
      (h k hk).trans (mul_le_mul_of_nonneg_right hCA.le (sq_nonneg _))
    exact_mod_cast hb
  · rintro ⟨A, hA, h⟩
    refine ⟨(A : ℝ), by exact_mod_cast hA, ?_⟩
    intro k hk
    exact_mod_cast (jacobsthalFunction_le_iff.mpr (h k hk))


/--
Let $h(k)$ be Jacobsthal's function, defined to as the minimal $m$ such that, if $n$ has at most $k$ prime factors, then in any set of $m$ consecutive integers there exists an integer coprime to $n$. Determine the order of magnitude of $h(k)$. In particular, is it true that $$h(k) \ll k^2?$$
-/
theorem erdos_970 : 
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  sorry

end Erdos970

theorem Erdos970.erdos_970.disproof : ¬ (type_of% @Erdos970.erdos_970) := sorry
