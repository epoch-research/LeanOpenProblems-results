import FormalConjecturesUtil
import Submission.FactorialBound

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

lemma isJacobsthalBound_factorial (k : ℕ) :
    IsJacobsthalBound k (k + 1).factorial :=
  exists_coprime_factorial_interval k

lemma IsJacobsthalBound.mono {k m m' : ℕ} (h : IsJacobsthalBound k m) (hm : m ≤ m') :
    IsJacobsthalBound k m' := by
  intro n hn hk a
  obtain ⟨i, hi, hc⟩ := h n hn hk a
  exact ⟨i, hi.trans_le hm, hc⟩

lemma jacobsthalFunction_isBound (k : ℕ) :
    IsJacobsthalBound k (jacobsthalFunction k) :=
  Nat.sInf_mem (s := {m : ℕ | IsJacobsthalBound k m})
    ⟨(k + 1).factorial, isJacobsthalBound_factorial k⟩

lemma isJacobsthalBound_iff (k m : ℕ) :
    IsJacobsthalBound k m ↔ jacobsthalFunction k ≤ m := by
  constructor
  · exact Nat.sInf_le (s := {m : ℕ | IsJacobsthalBound k m})
  · exact (jacobsthalFunction_isBound k).mono

lemma jacobsthalFunction_pos (k : ℕ) : 0 < jacobsthalFunction k := by
  obtain ⟨i, hi, _⟩ := jacobsthalFunction_isBound k 1 (by omega) (by simp) 0
  omega

lemma jacobsthalFunction_le_factorial (k : ℕ) :
    jacobsthalFunction k ≤ (k + 1).factorial :=
  (isJacobsthalBound_iff k _).mp (isJacobsthalBound_factorial k)

/--
Let $h(k)$ be Jacobsthal's function, defined to as the minimal $m$ such that, if $n$ has at most $k$ prime factors, then in any set of $m$ consecutive integers there exists an integer coprime to $n$. Determine the order of magnitude of $h(k)$. In particular, is it true that $$h(k) \ll k^2?$$
-/
theorem erdos_970 : 
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  sorry

end Erdos970

theorem Erdos970.erdos_970.disproof : ¬ (type_of% @Erdos970.erdos_970) := sorry
