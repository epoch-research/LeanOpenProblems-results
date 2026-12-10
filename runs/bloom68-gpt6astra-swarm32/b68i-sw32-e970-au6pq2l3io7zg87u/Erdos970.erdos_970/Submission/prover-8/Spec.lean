import FormalConjecturesUtil
import Submission.Support
import Submission.IntervalSieve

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
    IsJacobsthalBound k ((k + 1) * k.factorial) :=
  JacobsthalSupport.factorial_interval_bound k

lemma IsJacobsthalBound.mono {k m l : ℕ} (hm : IsJacobsthalBound k m)
    (hml : m ≤ l) : IsJacobsthalBound k l := by
  intro n hn hc a
  obtain ⟨i, hi, hcop⟩ := hm n hn hc a
  exact ⟨i, hi.trans_le hml, hcop⟩

lemma isJacobsthalBound_jacobsthalFunction (k : ℕ) :
    IsJacobsthalBound k (jacobsthalFunction k) :=
  Nat.sInf_mem (s := {m : ℕ | IsJacobsthalBound k m})
    ⟨_, isJacobsthalBound_factorial k⟩

lemma jacobsthalFunction_le {k m : ℕ} (hm : IsJacobsthalBound k m) :
    jacobsthalFunction k ≤ m :=
  Nat.sInf_le hm

lemma jacobsthalFunction_le_iff {k m : ℕ} :
    jacobsthalFunction k ≤ m ↔ IsJacobsthalBound k m :=
  ⟨fun h => (isJacobsthalBound_jacobsthalFunction k).mono h, jacobsthalFunction_le⟩

lemma jacobsthalFunction_pos (k : ℕ) : 0 < jacobsthalFunction k := by
  obtain ⟨i, hi, _⟩ := isJacobsthalBound_jacobsthalFunction k 1 (by omega) (by simp) 0
  omega

lemma jacobsthalFunction_mono : Monotone jacobsthalFunction := by
  intro k l hkl
  apply jacobsthalFunction_le
  intro n hn hc a
  exact isJacobsthalBound_jacobsthalFunction l n hn (hc.trans hkl) a

lemma jacobsthalFunction_zero : jacobsthalFunction 0 = 1 := by
  have h := jacobsthalFunction_le (isJacobsthalBound_factorial 0)
  have hp := jacobsthalFunction_pos 0
  norm_num at h
  omega

lemma jacobsthalFunction_one : jacobsthalFunction 1 = 2 := by
  have h := jacobsthalFunction_le (isJacobsthalBound_factorial 1)
  norm_num at h
  obtain ⟨i, hi, hcop⟩ := isJacobsthalBound_jacobsthalFunction 1 2 (by omega) (by norm_num) 0
  have hip : 0 < i := by
    by_contra hz
    have hi0 : i = 0 := by omega
    norm_num [hi0] at hcop
  omega

/-- Conditional reduction only: a uniform quadratic-cost sieve certificate would
settle the conjecture. The hypothesis here has not been established. -/
lemma quadratic_bound_of_sieve_certificates (B : ℕ) (hB : 0 < B)
    (hcert : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      ∃ w : Finset ℕ → ℝ,
        (∀ T : Finset ℕ, T ⊆ P → T.Nonempty → (∑ D ∈ T.powerset, w D) ≤ 0) ∧
        (∑ D ∈ P.powerset, |w D|) <
          (B : ℝ) * (P.card + 1) ^ 2 *
            (∑ D ∈ P.powerset, w D / (∏ p ∈ D, (p : ℝ)))) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  refine ⟨(4 * B : ℕ), by positivity, ?_⟩
  intro k hk
  have hb : IsJacobsthalBound k (B * (k + 1) ^ 2) := by
    intro n hn hc a
    obtain ⟨w, hw, hnorm⟩ := hcert n.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    obtain ⟨i, hi, hcop⟩ := JacobsthalIntervalSieve.exists_coprime_of_lower_sieve
      n hn w (B * (n.primeFactors.card + 1) ^ 2) hw (by exact_mod_cast hnorm) a
    refine ⟨i, hi.trans_le ?_, hcop⟩
    gcongr
  have hsq : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have hnat : jacobsthalFunction k ≤ (4 * B) * k ^ 2 := by
    calc
      jacobsthalFunction k ≤ B * (k + 1) ^ 2 := jacobsthalFunction_le hb
      _ ≤ B * (4 * k ^ 2) := Nat.mul_le_mul_left B hsq
      _ = (4 * B) * k ^ 2 := by ring
  exact_mod_cast hnat

/--
Let $h(k)$ be Jacobsthal's function, defined to as the minimal $m$ such that, if $n$ has at most $k$ prime factors, then in any set of $m$ consecutive integers there exists an integer coprime to $n$. Determine the order of magnitude of $h(k)$. In particular, is it true that $$h(k) \ll k^2?$$
-/
theorem erdos_970 : 
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  sorry

end Erdos970

theorem Erdos970.erdos_970.disproof : ¬ (type_of% @Erdos970.erdos_970) := sorry
